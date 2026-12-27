import Test262SearchEffectsHeap

/-! Captured names and visible property effects are evaluated in program
order. Each explicit throw allocates a distinct error identity. Neither
a subsequent action nor the final return can run after an exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values

def raised {α : Type} (h : Realm) (kind : Fault) : Outcome State α :=
  let (id,t) := h.allocate SearchScripts.plain
  (.throwValue (.object id),{t with extra := {t.extra with errors := (id,kind) :: t.extra.errors}})

def matchesError (h : Realm) (expected : Fault) : Objects.Completion V → Bool
  | .typeError => expected == .typeError
  | .throwValue (.object i) =>
    (h.extra.errors.find? (fun p => p.1 == i)).any (fun p => p.2 == expected)
  | _ => false

def flag (h : Realm) (name : String) : Option Bool := do
  let .primitive (.flag b) ← lookup h name | none
  return b

def Action.run (h : Realm) : Action → Option (Outcome State Unit)
  | .assign id v => do
    guard (lookup h id).isSome
    let (value,t) ← evalTerm h v
    return (.normal (),bindName t id value)
  | .increment id => do
    let .primitive (.number x) ← lookup h id | none
    let n ← SearchScripts.naturalIndex x
    guard (n < 2^53)
    return (.normal (),bindName h id (.primitive (.number (.ofNat (n+1)))))
  | .write base key term => do
    let (.object i,next) ← evalTerm h base | none
    let k ← key.eval (project next)
    let (value,t) ← evalTerm next term
    return (.normal (),← SearchEffects.write t i k value)
  | .remove base key => do
    let (.object i,next) ← evalTerm h base | none
    let k ← key.eval (project next)
    return (.normal (),← SearchEffects.remove next i k)
  | .rejectIf name failure => do
    if ← flag h name then return raised h failure
    return (.normal (),h)

def End.run (h : Realm) (receiver : V) : End → Option (Outcome State V)
  | .normal v => (evalTerm h v).map fun (x,t) => (.normal x,t)
  | .receiver => some (.normal receiver,h)
  | .choose name yes no => do
    let (v,t) ← evalTerm h (if ← flag h name then yes else no)
    return (.normal v,t)
  | .fail e => some (raised h e)

def actions (h : Realm) : List Action → Option (Outcome State Unit)
  | [] => some (.normal (),h)
  | a :: rest =>
    (a.run h).bind fun out => Outcome.bind out (fun _ t => actions t rest)

def Program.run (h : Realm) (receiver : V) (p : Program) : Option (Outcome State V) :=
  (SearchEffects.actions h p.actions).bind fun out =>
    Outcome.bind out (fun _ t => p.result.run t receiver)

def Body.run (h : Realm) (receiver : V) : Body → Option (Outcome State V)
  | .simple program => program.run h receiver
  | .object methods =>
    let (v,t) := hookObject h SearchScripts.plain methods
    some (.normal v,t)
  | .install base key getter config next => do
    let t ← define h ⟨base,key,.getter (.simple getter),config⟩
    next.run t receiver

def note (h : Realm) (id : ObjectId) (receiver : V) : Realm :=
  {h with extra := {h.extra with calls := (id,receiver) :: h.extra.calls}}

def user (h : Realm) (id : ObjectId) (receiver : V) : Option (Outcome State V) := do
  let body ← findBody h id
  body.run (note h id receiver) receiver

theorem actions_stop {h t : Realm} {a : Action} {e : V}
    (failed : a.run h = some (.throwValue e,t)) (rest : List Action) :
    actions h (a :: rest) = some (.throwValue e,t) := by
  rw [actions,failed]
  rfl

theorem Program.stop {h t : Realm} {p : Program} {e : V}
    (failed : SearchEffects.actions h p.actions = some (.throwValue e,t)) (receiver : V) :
    p.run h receiver = some (.throwValue e,t) := by
  rw [Program.run,failed]
  rfl

theorem fresh_error (h : Realm) (e : Fault) :
    ∃ id t, (raised h e : Outcome State V) = (.throwValue (.object id),t) ∧
      h.node id = none ∧ t.node id = some SearchScripts.plain ∧
      t.extra.base = h.extra.base ∧ t.extra.calls = h.extra.calls ∧
      ∀ j old, h.node j = some old → t.node j = some old :=
  ⟨_,_,rfl,h.allocate_fresh SearchScripts.plain,h.node_allocate SearchScripts.plain,rfl,rfl,
    fun _ _ old => Heap.allocate_preserves old SearchScripts.plain⟩

end JsProof.Test262.SearchEffects
