import Test262IteratorResultCopySource

/-! Execute both empty sources in order, or construct a new
iterator retaining a single result object. Every method and both
receivers operate in the same evolving heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorResultCopy
open Objects
open IteratorTrace (Memory)
open IteratorPlan (Apply)
open IteratorGuest (Each loop each hooks)
open IteratorRows (start Started started trial Tried tried)
open IteratorLazy (select Selected selected create Created created)

def repeatOne (h : Memory) (a : Apply) (cls output : ObjectId) (x : Literal)
    (same : Bool) (tag : Values.Datum) : Option Memory := do
  let (i,t) ← create h cls none
  let calls := ops i (some output)
  let (b,j,u) ← start calls t i a
  let (.normal (.object k),v) ← IteratorConsumer.resume (hooks calls b) u j .next [] | none
  guard (compare u output k v x same tag)
  return v

def Repeated (h : Memory) (a : Apply) (cls output : ObjectId) (x : Literal)
    (same : Bool) (tag : Values.Datum) (v : Memory) :=
  ∃ i t b j u k, Created h cls none i t ∧ Started (ops i (some output)) t i a b j u ∧
    IteratorConsumer.Resumed (hooks (ops i (some output)) b) u j .next (.normal (.object k),v) ∧
    Compared u output k v x same tag

theorem repeated {h a cls output x same tag v}
    (ok : repeatOne h a cls output x same tag = some v) : Repeated h a cls output x same tag v := by
  obtain ⟨⟨i,t⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,j,u⟩,helper,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨endTag,w⟩,resumed,more⟩ := Assign.bind_some_iff.mp more
  cases endTag with
  | normal value =>
    cases value with
    | object k =>
      obtain ⟨_,checked,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨i,t,b,j,u,k,created made,started helper,IteratorConsumer.resumed resumed,
        compared (GeneratorMeta.guarded checked)⟩
    | _ => cases more
  | _ => cases more

def run (src : Source) (c : Context) (a : Apply) (h : Memory) : Option Memory := do
  match src,c with
  | .empty goal,.empty _ i arr =>
    let t ← select h [.object i,.object arr]
    let u ← trial (ops i none) t i a goal
    trial (ops i none) u arr a goal
  | .repeated x same tag,.repeated cls outputId => repeatOne h a cls outputId x same tag
  | _,_ => none

inductive Ran : Source → Context → Apply → Memory → Memory → Prop where
  | empty : Selected h [.object i,.object arr] t →
      Tried (ops i none) t i a goal u → Tried (ops i none) u arr a goal v →
      Ran (.empty goal) (.empty cls i arr) a h v
  | repeated : Repeated h a cls outputId x same tag v →
      Ran (.repeated x same tag) (.repeated cls outputId) a h v

theorem ran {s c a h v} (ok : run s c a h = some v) : Ran s c a h v := by
  unfold run at ok
  split at ok
  · obtain ⟨t,selectedRows,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,first,second⟩ := Assign.bind_some_iff.mp more
    exact .empty (selected selectedRows) (tried first) (tried second)
  · exact .repeated (repeated ok)
  · cases ok

def execute (p : Program) : Option Memory := do
  let (c,h) ← setup p
  loop (run p.source c) p.methods h

def check (p : Program) := (execute p).isSome

def Verified (p : Program) := ∃ c h v, Prepared p c h ∧ Each (Ran p.source c) p.methods h v

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases e : execute p with
  | none => rw [e] at ok; cases ok
  | some v =>
    unfold execute at e
    obtain ⟨⟨c,h⟩,made,done⟩ := Assign.bind_some_iff.mp e
    exact ⟨c,h,v,setup_ok made,each ran done⟩

end JsProof.Test262.IteratorResultCopy
