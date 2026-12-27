import Test262AsyncPromiseDispatchVisit

/-!
Forward the actual argument list. Probes run in the synchronous call or
in the own then method. An assertion can abort before subscription. For
the admitted wrappers all synchronous assertions precede the increment.
The successful walk consumes the same cached descriptor at every step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Ledger bindSome)

def increase (tracked : Bool) (value n : Nat) : Nat := if tracked then value+n else value

theorem increase_zero (tracked : Bool) (value : Nat) : increase tracked value 0 = value := by
  cases tracked <;> rfl

theorem increase_join (tracked : Bool) (value a b : Nat) :
    increase tracked (increase tracked value a) b = increase tracked value (a+b) := by
  cases tracked with
  | false => rfl
  | true => exact Nat.add_assoc _ _ _

def Counts.add (c : Counts) (ctx : Context) (n : Nat) : Counts :=
  {c with
    base := increase (ctx.selected.wrapper == some .native) c.base n
    subclass := increase (ctx.selected.wrapper == some .custom) c.subclass n
    thenCalls := increase (isThenCount ctx.setup) c.thenCalls n}

theorem Counts.add_zero (c : Counts) (ctx : Context) : c.add ctx 0 = c := by
  simp only [add,increase_zero]

theorem Counts.add_join (c : Counts) (ctx : Context) (a b : Nat) :
    (c.add ctx a).add ctx b = c.add ctx (a+b) := by
  simp only [add,increase_join]

structure Cursor where
  ledger : Ledger
  counts : Counts
  index : Nat := 0
  deriving Repr

def Cursor.next (s : Cursor) (ctx : Context) (post : Ledger) : Cursor :=
  ⟨post,s.counts.add ctx 1,s.index+1⟩

def trial (ctx : Context) (s : Cursor) (x : Argument) :
    Option (Except Cursor Ledger) := do
  if accepted (checksResolve ctx.selected [x]) then
    let (t,id) ← resolve s.ledger (ctx.selected.delegate x)
    if accepted (checksThen ctx s.counts.thenCalls id) then
      return .ok (← subscribe ctx t s.index id)
    else return .error {s with ledger := t}
  else return .error s

def Sent (ctx : Context) (s : Cursor) (x : Argument) (after : Ledger) : Prop :=
  (∀ b ∈ checksResolve ctx.selected [x], b = true) ∧
  ∃ t id, resolve s.ledger (ctx.selected.delegate x) = some (t,id) ∧
    (∀ b ∈ checksThen ctx s.counts.thenCalls id, b = true) ∧
    subscribe ctx t s.index id = some after

theorem trial_iff (ctx : Context) (s : Cursor) (x : Argument) (after : Ledger) :
    trial ctx s x = some (.ok after) ↔ Sent ctx s x after := by
  unfold trial Sent
  constructor
  · intro ok
    cases first : accepted (checksResolve ctx.selected [x]) <;> rw [first] at ok
    · cases ok
    · obtain ⟨⟨t,id⟩,returned,ok⟩ := bindSome ok
      dsimp only at ok
      cases second : accepted (checksThen ctx s.counts.thenCalls id) <;> rw [second] at ok
      · cases ok
      · obtain ⟨_,added,done⟩ := bindSome ok
        cases done
        exact ⟨(accepted_iff _).mp first,t,id,returned,(accepted_iff _).mp second,added⟩
  · rintro ⟨first,t,id,returned,second,added⟩
    rw [ite_eq_left ((accepted_iff _).mpr first),returned]
    change (if accepted (checksThen ctx s.counts.thenCalls id) then
      subscribe ctx t s.index id >>= fun a => some (Except.ok a : Except Cursor Ledger)
      else some (.error {s with ledger := t})) = some (.ok after)
    rw [ite_eq_left ((accepted_iff _).mpr second),added]
    rfl

def walk (ctx : Context) (s : Cursor) : List Argument → Option (Except Cursor Cursor)
  | [] => some (.ok s)
  | x::xs => do
    match ← trial ctx s x with
    | .error rejected => return .error rejected
    | .ok after => walk ctx (s.next ctx after) xs

inductive Registered (ctx : Context) : Cursor → List Argument → Cursor → Prop
  | done {s} : Registered ctx s [] s
  | next {s x xs after final} : Sent ctx s x after →
      Registered ctx (s.next ctx after) xs final → Registered ctx s (x::xs) final

theorem walk_iff (ctx : Context) (s : Cursor) (args : List Argument) (last : Cursor) :
    walk ctx s args = some (.ok last) ↔ Registered ctx s args last := by
  induction args generalizing s with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro steps; cases steps; rfl
  | cons x xs ih =>
    rw [walk]
    constructor
    · intro ok
      obtain ⟨r,hit,ran⟩ := bindSome ok
      cases r with
      | error => cases ran
      | ok after => exact .next ((trial_iff _ _ _ _).mp hit) ((ih _).mp ran)
    · intro steps
      cases steps with
      | next sent more =>
        rw [(trial_iff _ _ _ _).mpr sent]
        exact (ih _).mpr more

theorem Registered.effects {ctx s args last} (ran : Registered ctx s args last) :
    last.index = s.index + args.length ∧ last.counts = s.counts.add ctx args.length := by
  induction ran with
  | done => exact ⟨rfl,(Counts.add_zero _ _).symm⟩
  | @next s x xs after final _ _ ih =>
    obtain ⟨n,c⟩ := ih
    simp only [Cursor.next,Counts.add_join,List.length_cons,Nat.add_assoc,Nat.one_add] at n c ⊢
    exact ⟨n,c⟩

theorem Registered.gets {ctx s args last} (ran : Registered ctx s args last) :
    last.counts.gets = s.counts.gets := by
  rw [ran.effects.2]
  rfl

theorem Registered.getter_calls {op reasons args s last c}
    (hit : cache (.getter reasons) .direct = some c)
    (ran : Registered ⟨op,.getter reasons,args,c⟩ s args last) :
    last.counts.gets = s.counts.gets ∧ last.counts.base = s.counts.base + args.length ∧
      last.counts.subclass = s.counts.subclass := by
  cases hit
  rw [ran.effects.2]
  exact ⟨rfl,rfl,rfl⟩

theorem Registered.custom_calls {op values args s last c}
    (hit : cache (.numbered true values) (.explicit .custom) = some c)
    (ran : Registered ⟨op,.numbered true values,args,c⟩ s args last) :
    last.counts.subclass = s.counts.subclass + args.length ∧
      last.counts.base = s.counts.base ∧ last.counts.gets = s.counts.gets := by
  cases hit
  rw [ran.effects.2]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseDispatch
