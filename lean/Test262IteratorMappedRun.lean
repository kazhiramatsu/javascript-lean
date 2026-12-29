import Test262IteratorMappedEnter

/-! An explicit .next(argument) evaluates its primitive argument but
ignores it at helper entry. All subsequent requests and writes use
the heap from the preceding step, regardless of which helper ran. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open Objects Values
open IteratorTrace (Memory)
open IteratorPlan (staticRead static_get)
open IteratorConsumer (resume Resumed resumed ignores)
open GeneratorMeta (V guarded)

inductive Which where
  | first | second
  deriving Repr, Lean.ToExpr

def helper (g : Group) : Which → Option ObjectId
  | .first => some g.first
  | .second => g.second

inductive Command where
  | push (x : Nat)
  | next (target : Which) (arg : Option Datum) (done : Bool) (expected : Datum)
  deriving Repr, Lean.ToExpr

def args : Option Datum → List V
  | none => []
  | some d => [.primitive d]

def resultKey (done : Bool) : Key :=
  if done then IteratorResult.doneKey else IteratorResult.valueKey

def step (g : Group) (h : Memory) : Command → Option Memory
  | .push n => do
    let i ← g.fns.base.named
    push h i [IteratorQuota.number n]
  | .next who arg done expected => do
    let i ← helper g who
    let (.normal (.object j),t) ← resume (hooks g.fns g.first) h i .next (args arg) | none
    guard (decide (staticRead t j (resultKey done) = some (.primitive expected)))
    return t

inductive Checked (g : Group) (h : Memory) : Command → Memory → Prop where
  | push : g.fns.base.named = some i → Pushed h i [IteratorQuota.number n] t →
      Checked g h (.push n) t
  | next : helper g who = some i → Resumed (hooks g.fns g.first) h i .next (.normal (.object j),t) →
      (∀ vs, resume (hooks g.fns g.first) h i .next vs = some (.normal (.object j),t)) →
      Read t j (resultKey done) (.primitive expected) → Checked g h (.next who arg done expected) t

theorem checked {g h c t} (ok : step g h c = some t) : Checked g h c t := by
  cases c with
  | push =>
    rw [step] at ok
    obtain ⟨_,name,ran⟩ := Assign.bind_some_iff.mp ok
    exact .push name (pushed ran)
  | next =>
    rw [step] at ok
    obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .next id (resumed ran) (fun _ => ran) (static_get (of_decide_eq_true (guarded test)))
    · cases rest

def run (g : Group) (h : Memory) : List Command → Option Memory
  | [] => some h
  | c :: cs => do
    let t ← step g h c
    run g t cs

inductive Steps (g : Group) : Memory → List Command → Memory → Prop where
  | done : Steps g h [] h
  | more : Checked g h c t → Steps g t cs u → Steps g h (c::cs) u

theorem steps {g h cs u} (ok : run g h cs = some u) : Steps g h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨_,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (checked head) (ih tail)

structure Program where
  plan : Plan
  commands : List Command
  deriving Repr, Lean.ToExpr

def execute (p : Program) : Option Memory := do
  let (g,h) ← enter p.plan
  run g h p.commands

def check (p : Program) := (execute p).isSome

def Verified (p : Program) := ∃ g h u, Entered p.plan g h ∧ Steps g h p.commands u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p with
  | none => rw [hit] at ok; cases ok
  | some u =>
    unfold execute at hit
    obtain ⟨⟨g,h⟩,prepared,ran⟩ := Assign.bind_some_iff.mp hit
    exact ⟨g,h,u,entered prepared,steps ran⟩

end JsProof.Test262.IteratorMapped
