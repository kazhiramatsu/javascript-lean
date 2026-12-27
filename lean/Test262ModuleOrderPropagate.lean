import Test262ModuleOrderState

/-!
The two entries are distinct roots with a dynamic import reaction each.
Require both subscriptions and the shared waiting edge before invoking
the generic path rule. Other jobs and promises survive propagation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Objects
open ModuleTree (allowed)

def path := [Reaction.publish .leaf,.publish .parent]

-- Only publication reactions designate a top-level capability.
def slotAt (b a : Nat) : Reaction → Nat
  | .publish .leaf => b
  | .publish .parent => a
  | _ => 0

def alone (s : Engine) (id : Nat) (r : Reaction) : Bool :=
  match s.lookup id with
  | some (.pending [k]) => decide (k = r)
  | _ => false

theorem alone_iff (s : Engine) (id : Nat) (r : Reaction) :
    alone s id r = true ↔ s.lookup id = some (.pending [r]) := by
  unfold alone
  cases s.lookup id with
  | none => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  | some v =>
    cases v with
    | settled => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
    | pending ks =>
      cases ks with
      | nil => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
      | cons k ks =>
        cases ks with
        | cons => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
        | nil =>
          constructor
          · intro h
            change decide (k = r) = true at h
            cases of_decide_eq_true h
            rfl
          · intro h
            cases h
            exact decide_eq_true rfl

def endpoints (w : World) : Option (Nat × Nat) := do
  let b ← w.id (.top .leaf)
  let a ← w.id (.top .parent)
  guard (decide (b ≠ a))
  guard (alone w.engine b (.publish .leaf))
  guard (alone w.engine a (.publish .parent))
  return (b,a)

theorem waiting {w b a} (ok : endpoints w = some (b,a)) :
    Waiting (slotAt b a) path w.engine := by
  unfold endpoints at ok
  obtain ⟨b',_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a',_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ne,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,left,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,right,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  constructor
  · change [b,a].Nodup
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨(by intro h; cases h),.nil⟩⟩
    exact fun mem => of_decide_eq_true (allowed ne) (List.mem_singleton.mp mem)
  · intro r mem
    cases mem with
    | head => exact (alone_iff _ _ _).mp (allowed left)
    | tail _ h =>
      cases h with
      | head => exact (alone_iff _ _ _).mp (allowed right)
      | tail _ h => cases h

def propagate (ed : Edition) (w : World) (c : Completion) : Option World := do
  let (b,a) ← endpoints w
  let t ← deliver (slotAt b a) c (calls ed c path) w.engine
  return {w with engine := t}

theorem propagate_fifo {ed w c last} (ok : propagate ed w c = some last) :
    last.engine.queue = w.engine.queue ++ Async.jobs (calls ed c path) c.result ∧
    last.engine.unhandled = w.engine.unhandled ∧
    ∃ b a, endpoints w = some (b,a) ∧
      Delivered (slotAt b a) (calls ed c path) c w.engine last.engine := by
  unfold propagate at ok
  obtain ⟨⟨b,a⟩,ids,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨u,done⟩ := (waiting ids).completes ed c
  cases Option.some.inj (ran.symm.trans done.ran)
  exact ⟨done.fifo,done.handled,b,a,ids,done⟩

end JsProof.Test262.ModuleOrder
