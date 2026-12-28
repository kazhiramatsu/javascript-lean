import Test262PrototypeChangeEval

/-! Each statement consumes the heap left by its predecessor. Successful
calls and caught TypeErrors use distinct rules. An unsupported callback
cannot be accepted as the asserted exception. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open Objects
open DescriptorScripts (Store State V root)

def initial (optional : Bool) (items : List Item) : Store :=
  items.foldl (fun h cmd => match cmd with
    | .declare x _ => DescriptorScripts.reserve h x
    | _ => h) (start optional)

def bindValue (h : Store) (x : String) (rhs : Action) : Option Store := do
  guard (DescriptorScripts.lookup h x).isSome
  let (v,t) ← normal h rhs
  return DescriptorScripts.bindName t x v

def step (h : Store) : Item → Option Store
  | .declare _ none => some h
  | .declare x (some rhs) | .write x rhs => bindValue h x rhs
  | .effect cmd => do return (← normal h cmd).2
  | .same cmd expected => do
    let (v,t) ← normal h cmd
    let (w,u) ← atom t expected
    guard (Test262.Properties.same v w)
    return u
  | .throws cmd => do
    let (.typeError,t) ← eval h cmd | none
    guard (!t.extra.invalid)
    return t
  | .absent name field => do
    let .object i ← DescriptorScripts.lookup h name | none
    guard (decide (functionProto < i))
    let o ← h.node i
    guard ((o.own (.string field)).isNone)
    return h
  | .binding d => do
    guard (decide (Strings.Require.require (.primitive d) = .normal (.primitive d)))
    return h

def Bound (h : Store) (x : String) (rhs : Action) (u : Store) :=
  (DescriptorScripts.lookup h x).isSome = true ∧ ∃ v t,
    eval h rhs = some (.normal v,t) ∧ t.extra.invalid = false ∧
    u = DescriptorScripts.bindName t x v

def Stepped (h : Store) (cmd : Item) (u : Store) : Prop :=
  match cmd with
  | .declare _ none => u = h
  | .declare x (some rhs) | .write x rhs => Bound h x rhs u
  | .effect action => ∃ v, eval h action = some (.normal v,u) ∧ u.extra.invalid = false
  | .same action expected => ∃ v t w,
    eval h action = some (.normal v,t) ∧ t.extra.invalid = false ∧
    atom t expected = some (w,u) ∧ Test262.Properties.same v w = true
  | .throws action => eval h action = some (.typeError,u) ∧ u.extra.invalid = false
  | .absent name field => ∃ i o,
    DescriptorScripts.lookup h name = some (.object i) ∧ functionProto < i ∧ h.node i = some o ∧
    o.own (.string field) = none ∧ u = h
  | .binding d => Strings.Require.require (.primitive d) = .normal (.primitive d) ∧ u = h

theorem bound (ok : bindValue h x rhs = some u) : Bound h x rhs u := by
  obtain ⟨declared,ok⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨v,t⟩,normal,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨declared,v,t,(normal_iff.mp normal).1,(normal_iff.mp normal).2,rfl⟩

theorem stepped (ok : step h cmd = some u) : Stepped h cmd u := by
  cases cmd with
  | declare x rhs =>
    cases rhs with
    | none => exact (Option.some.inj ok).symm
    | some rhs => exact bound ok
  | write => exact bound ok
  | effect action =>
    rw [step] at ok
    obtain ⟨⟨v,t⟩,normal,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨v,normal_iff.mp normal⟩
  | same action expected =>
    rw [step] at ok
    obtain ⟨⟨v,t⟩,normal,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨w,t'⟩,expected,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨agreement,done⟩ := DescriptorScripts.guard_then.mp ok
    cases done
    exact ⟨v,t,w,(normal_iff.mp normal).1,(normal_iff.mp normal).2,expected,agreement⟩
  | throws action =>
    rw [step] at ok
    obtain ⟨⟨exit,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    cases exit with
    | normal | throwValue => cases ok
    | typeError =>
      obtain ⟨good,done⟩ := DescriptorScripts.guard_then.mp ok
      cases done
      exact ⟨ran,(Bool.not_eq_true' _).mp good⟩
  | absent name field =>
    rw [step] at ok
    obtain ⟨ref,named,ok⟩ := Assign.bind_some_iff.mp ok
    cases ref with
    | symbol | primitive => cases ok
    | object i =>
      obtain ⟨user,ok⟩ := DescriptorScripts.guard_then.mp ok
      obtain ⟨o,live,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨missing,done⟩ := DescriptorScripts.guard_then.mp ok
      cases done
      cases absent : o.own (.string field) with
      | none => exact ⟨i,o,named,of_decide_eq_true user,live,absent,rfl⟩
      | some => rw [absent] at missing; cases missing
  | binding d =>
    rw [step] at ok
    obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp ok
    cases done
    exact ⟨of_decide_eq_true valid,rfl⟩

def run (h : Store) : List Item → Option Store
  | [] => some h
  | cmd :: rest => do run (← step h cmd) rest

inductive Runs : Store → List Item → Store → Prop
  | done : Runs h [] h
  | cons : Stepped h cmd t → Runs t rest u → Runs h (cmd :: rest) u

theorem executed (ok : run h items = some u) : Runs h items u := by
  induction items generalizing h with
  | nil => cases ok;exact .done
  | cons cmd tail ih =>
    rw [run] at ok
    obtain ⟨t,first,more⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih more)

def observation : Item → Bool
  | .same .. | .throws .. | .absent .. => true
  | _ => false

def accepts (optional : Bool) (items : List Item) :=
  items.any observation && (run (initial optional items) items).isSome

theorem accepted {optional : Bool} (ok : accepts optional items = true) :
    items.any observation = true ∧ ∃ out, Runs (initial optional items) items out := by
  obtain ⟨observes,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases ran : run (initial optional items) items with
  | none => rw [ran] at ok;cases ok
  | some u => exact ⟨observes,u,executed ran⟩

end JsProof.Test262.PrototypeChange
