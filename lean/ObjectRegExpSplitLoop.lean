import ObjectRegExpSplitProgress

/-! The terminal substring is appended only after the scan reaches
the end of the subject without an earlier limit exit. The fuel bounds
the witnessed trace. No budget exhaustion yields a JavaScript value. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (Ops)
variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S} {x : Cursor}

def suffix (q : Request) (x : Cursor) := Value.primitive (.text (q.subject.drop x.prev))

def next (ops : Ops S) (q : Request) (x : Cursor) (h : Heap S) : Option (Reply S) :=
  if x.index < q.subject.length then probe ops q x h
  else (append h q.array x.count (suffix q x)).map fun t => (.normal none,t)

def Next (ops : Ops S) (q : Request) (x : Cursor) (h : Heap S) (out : Reply S) :=
  if x.index < q.subject.length then Probe ops q x h out
  else ∃ t, Appended h q.array x.count (suffix q x) t ∧ out = (.normal none,t)

theorem next_iff : next ops q x h = some out ↔ Next ops q x h out := by
  rw [next,Next]
  split
  · exact probe_iff
  · constructor
    · intro hit
      cases pushed : append h q.array x.count (suffix q x) with
      | none => rw [pushed] at hit;cases hit
      | some t => rw [pushed] at hit;cases hit;exact ⟨t,append_iff.mp pushed,rfl⟩
    · rintro ⟨t,got,rfl⟩
      rw [append_iff.mpr got];rfl

abbrev Action := PostTest.Action (Completion Value)
abbrev State (S : Type) := Cursor × Heap S
variable {a b : State S}

def classify (array : ObjectId) (x : Cursor) : Reply S → Action × State S
  | (.normal none,t) => (.exit (.normal (.object array)),x,t)
  | (.normal (some y),t) => (.again,y,t)
  | (.throwValue e,t) => (.exit (.throwValue e),x,t)
  | (.typeError,t) => (.exit .typeError,x,t)

def step (ops : Ops S) (q : Request) (a : State S) := do
  let result ← next ops q a.1 a.2
  return classify q.array a.1 result

def Step (ops : Ops S) (q : Request) (a : State S) (action : Action) (b : State S) :=
  ∃ result, Next ops q a.1 a.2 result ∧ classify q.array a.1 result = (action,b)

theorem step_iff : step ops q a = some (action,b) ↔ Step ops q a action b := by
  constructor
  · intro ok
    obtain ⟨result,hit,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨result,next_iff.mp hit,Option.some.inj done⟩
  · rintro ⟨result,hit,eq⟩
    rw [step,next_iff.mpr hit]
    exact congrArg some eq

theorem continues (valid : Valid q a.1) (go : Step ops q a .again b) : Progress q a.1 b.1 := by
  obtain ⟨⟨reply,t⟩,hit,eq⟩ := go
  rw [Next] at hit
  split at hit
  next lt =>
    cases reply with
    | normal item =>
      cases item with
      | none => cases eq
      | some y => cases eq;exact progress valid lt hit
    | _ => cases eq
  next =>
    obtain ⟨_,_,last⟩ := hit
    cases last
    cases eq

theorem loop_iff : PostTest.run (step ops q) fuel a = some (c,b) ↔
    PostTest.Within (Step ops q) fuel a c b := PostTest.within_iff step_iff

theorem complete : (∃ fuel, PostTest.run (step ops q) fuel a = some (c,b)) ↔
    PostTest.Ran (Step ops q) a c b := by
  constructor
  · rintro ⟨_,hit⟩
    exact PostTest.erase (loop_iff.mp hit)
  · intro ran
    obtain ⟨n,all⟩ := PostTest.finite ran
    exact ⟨n,loop_iff.mpr (all n (Nat.le_refl n))⟩

def first (h : Heap S) : State S := (⟨0,0,0⟩,h)

def scan (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) :
    Option (Outcome S Value) := do
  let (c,y) ← PostTest.run (step ops q) fuel (first h)
  return (c,y.2)

def Scanned (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) (out : Outcome S Value) :=
  ∃ c y, PostTest.Within (Step ops q) fuel (first h) c y ∧ (c,y.2) = out

theorem scan_iff : scan ops q fuel h = some out ↔ Scanned ops q fuel h out := by
  constructor
  · intro hit
    obtain ⟨⟨c,y⟩,ran,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨c,y,loop_iff.mp ran,Option.some.inj done⟩
  · rintro ⟨c,y,ran,eq⟩
    rw [scan,loop_iff.mpr ran]
    exact congrArg some eq

theorem unique (left : Scanned ops q m h x₁) (right : Scanned ops q n h x₂) : x₁ = x₂ := by
  obtain ⟨c,u,ran,rfl⟩ := left
  obtain ⟨d,v,other,rfl⟩ := right
  obtain ⟨rfl,rfl⟩ := PostTest.unique (loop_iff.mpr ran) (loop_iff.mpr other)
  rfl

end JsProof.Objects.RegExpSplit
