import Test262FieldSyntax

/-!
Independent symbol identities and function object identities. The
prelude is evaluated before class definition. Every computed label in
this fragment is a primitive or an immutable binding.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

abbrev Env := List (String × Objects.Value)

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

def allocate (env : Env) (h : Store) : Seed → Objects.Value × Store
  | .text t => (.primitive (.text t),h)
  | .symbol => (.symbol env.length,h)
  | .function =>
    let (id,after) := h.allocate {}
    (.object id,after)

theorem function_fresh (env : Env) (h : Store) :
    ∃ id after, allocate env h .function = (.object id,after) ∧
      h.node id = none ∧ after.node id = some {} ∧
      ∀ j o, h.node j = some o → after.node j = some o :=
  ⟨_,_,rfl,h.allocate_fresh {},h.node_allocate {},fun _ _ same =>
    Heap.allocate_preserves same {}⟩

def extend (env : Env) (h : Store) (b : Binding) : Env × Store :=
  let (v,next) := allocate env h b.seed
  ((b.name,v) :: env,next)

def Bounded (env : Env) : Prop :=
  ∀ name id, lookup name env = some (.symbol id) → id < env.length

theorem new_symbol {env : Env} (bound : Bounded env) (name : String) (h : Store) :
    lookup name env ≠ some (allocate env h .symbol).1 := by
  intro hit
  exact Nat.lt_irrefl _ (bound name env.length hit)

theorem Bounded.extend {env : Env} (bound : Bounded env) (h : Store) (b : Binding) :
    Bounded (Fields.extend env h b).1 := by
  intro name id found
  change lookup name ((b.name,(allocate env h b.seed).1) :: env) = some (.symbol id) at found
  change id < env.length + 1
  rw [lookup] at found
  split at found
  · cases seed : b.seed with
    | text | function => rw [seed] at found; cases found
    | symbol => rw [seed] at found; cases found; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (bound name id found)

def bindings (env : Env) (h : Store) : List Binding → Option (Env × Store)
  | [] => some (env,h)
  | b :: bs =>
    if lookup b.name env = none then
      let next := extend env h b
      bindings next.1 next.2 bs
    else none

theorem bounded_bindings {env h bs names after}
    (run : bindings env h bs = some (names,after)) (start : Bounded env) :
    Bounded names := by
  induction bs generalizing env h with
  | nil => cases run; exact start
  | cons b bs ih =>
    rw [bindings] at run
    split at run
    · exact ih run (start.extend _ _)
    · cases run

def Scalar.eval (env : Env) : Scalar → Option Objects.Value
  | .literal v => some (.primitive v)
  | .natural n => some (.primitive (.number (.ofNat n)))
  | .variableName name => lookup name env

def Label.eval (env : Env) : Label → Option Key
  | .text t => some (.string t)
  | .natural n =>
    if n ≤ 9007199254740991 then some (.string (units (toString n))) else none
  | .variableName name =>
    match lookup name env with
    | some (.primitive (.text t)) => some (.string t)
    | some (.symbol id) => some (.symbol id)
    | _ => none

def Label.resolve (env : Env) (label : Label) : Option Key := do
  let key ← label.eval env
  if ordinary key then some key else none

theorem resolved {env label key} (ok : Label.resolve env label = some key) :
    label.eval env = some key ∧ ordinary key = true := by
  rw [Label.resolve] at ok
  obtain ⟨k,hit,next⟩ := splitBind ok
  change (if ordinary k then some k else none) = some key at next
  split at next
  · rename_i safe; cases next; exact ⟨hit,safe⟩
  · cases next

theorem symbol_reference {env name id} (hit : lookup name env = some (.symbol id)) :
    Label.resolve env (.variableName name) = some (.symbol id) := by
  rw [Label.resolve,Label.eval,hit]
  rfl

theorem symbol_distinct {env x y i j} (a : lookup x env = some (.symbol i))
    (b : lookup y env = some (.symbol j)) (different : i ≠ j) :
    Label.resolve env (.variableName x) ≠ Label.resolve env (.variableName y) := by
  rw [symbol_reference a,symbol_reference b]
  intro eq
  cases eq
  exact different rfl

structure Resolved where
  isStatic : Bool
  key : Key
  value : Objects.Value
  deriving Repr, DecidableEq

def resolveAll (env : Env) : List Item → Option (List Resolved)
  | [] => some []
  | item :: later => do
    let key ← item.key.resolve env
    let v ← item.value.eval env
    return ⟨item.isStatic,key,v⟩ :: (← resolveAll env later)

inductive Resolution (env : Env) : List Item → List Resolved → Prop
  | done : Resolution env [] []
  | step : key.eval env = some k → ordinary k = true → value.eval env = some v →
      Resolution env rest fields →
      Resolution env (⟨flag,key,value⟩ :: rest) (⟨flag,k,v⟩ :: fields)

theorem resolution {env items fields} (done : resolveAll env items = some fields) :
    Resolution env items fields := by
  induction items generalizing fields with
  | nil => cases done; exact .done
  | cons item later ih =>
    rw [resolveAll] at done
    obtain ⟨key,hit,done⟩ := splitBind done
    obtain ⟨v,value,done⟩ := splitBind done
    obtain ⟨tail,rest,done⟩ := splitBind done
    cases done
    exact .step (resolved hit).1 (resolved hit).2 value (ih rest)
end JsProof.Test262.Classes.Fields
