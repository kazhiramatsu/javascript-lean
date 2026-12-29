import Test262IteratorHTMLDDARealm

/-! Evaluate both assert.sameValue arguments left to right. Source
arrays are fresh and their elements are read by the indexed iterator.
Early returns and the exhausted branch use the eager iterator machine. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorHTMLDDA
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory data)
open IteratorInputs (callback dispatch dispatched Dispatched)
open IteratorForeign (Read access read)
open IteratorMapped (openArray Opened opened)
open IteratorGuest (context)

def invoke (h : Memory) (v : V) (q : Query) : Option (V × Memory) := do
  let (a,t) ← literal h [v]
  let (b,u) ← openArray t a none
  guard (access u b.source (key q.method.label) (.object q.method.id))
  let (.normal w,z) ← dispatch (context (ops b)) 4 q.method u (.object b.source)
      (.object callback) none | none
  guard (!(data z).invalid)
  return (w,z)

def Invoked (h : Memory) (v : V) (q : Query) (w : V) (z : Memory) : Prop := ∃ a t b u,
  Literal h [v] a t ∧ Opened t a none b u ∧
  Read u b.source (key q.method.label) (.object q.method.id) ∧
  Dispatched (context (ops b)) 4 q.method u (.object b.source) (.object callback)
    none (.normal w,z) ∧ (data z).invalid = false

theorem invoked {h v q w z} (ok : invoke h v q = some (w,z)) : Invoked h v q w z := by
  unfold invoke at ok
  obtain ⟨⟨a,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,u⟩,ready,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨_,clean,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    have clean' := guarded clean
    rw [Bool.not_eq_true'] at clean'
    exact ⟨a,t,b,u,allocated made,opened ready,read (guarded got),dispatched ran,
      clean'⟩
  · cases rest

abbrev Env := Names × Memory

def execute (s : Env) : Command → Option Env
  | .bindName name a => do
    let (v,h) ← eval s.1 s.2 a
    return ((name,v) :: s.1,h)
  | .compare q a b => do
    let (v,h) ← eval s.1 s.2 a
    let (w,t) ← invoke h v q
    let (x,u) ← eval s.1 t b
    guard (Identity.same w x)
    return (s.1,u)

inductive Executed : Env → Command → Env → Prop where
  | bindName : Evaluates names h a v t → Executed (names,h) (.bindName name a) ((name,v)::names,t)
  | compare : Evaluates names h a v t → Invoked t v q w u →
      Evaluates names u b w z → Executed (names,h) (.compare q a b) (names,z)

theorem executed {s c t} (ok : execute s c = some t) : Executed s c t := by
  cases c <;> unfold execute at ok
  · obtain ⟨⟨_,_⟩,ran,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .bindName (evaluated ran)
  · obtain ⟨⟨_,_⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,exp,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    cases (Identity.same_iff _ _).mp (guarded same)
    exact .compare (evaluated got) (invoked ran) (evaluated exp)

def run (s : Env) : List Command → Option Env
  | [] => some s
  | c::cs => do run (← execute s c) cs

inductive Steps : Env → List Command → Env → Prop where
  | done : Steps s [] s
  | step : Executed s c t → Steps t cs z → Steps s (c::cs) z

theorem steps {s cs z} (ok : run s cs = some z) : Steps s cs z := by
  induction cs generalizing s with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .step (executed first) (ih rest)

def check (p : Program) := (run ([],initial) p.body).isSome
def Verified (p : Program) := ∃ z, Steps ([],initial) p.body z

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run ([],initial) p.body with
  | none => rw [ran] at ok; cases ok
  | some z => exact ⟨z,steps ran⟩

end JsProof.Test262.IteratorHTMLDDA
