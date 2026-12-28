import Test262ApplyEffectsTrace

/-!
The two expected exception constructors are distinct. A throwing
getter appends its visit and allocates a Test262Error at the next
fresh identity. Reflect.apply on a primitive list leaves the heap
unchanged. Every negative assertion preserves the call counter.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

def thrownState (h : Store) (i : ObjectId) : Store :=
  let record := {h.extra with getters := h.extra.getters ++ [(throwing,.object i)]}
  (({h with extra := record} : Store).allocate (plain errorProto)).2

def fault (h : Store) : V := .object h.nodes.length

theorem throwing_exact (h : Store) (i : ObjectId) :
    getters throwing (.object i) [] h = (.throwValue (fault h),thrownState h i) := rfl

theorem error_created (h : Store) (i : ObjectId) :
    h.node h.nodes.length = none ∧
    (thrownState h i).node h.nodes.length = some (plain errorProto) ∧
    (thrownState h i).extra.calls = h.extra.calls ∧
    (thrownState h i).extra.count = h.extra.count ∧
    (thrownState h i).extra.getters = h.extra.getters ++ [(throwing,.object i)] := by
  let a : State := {h.extra with getters := h.extra.getters ++ [(throwing,Objects.Value.object i)]}
  exact ⟨h.allocate_fresh (plain errorProto),
    Heap.node_allocate ({h with extra := a} : Store) (plain errorProto),rfl,rfl,rfl⟩

def tryInput (method : Method) (body : Body) (strict : Bool) (h : Store)
    (input : V) (expected : Exception) : Option Store :=
  let test := runList method strict body h (.primitive .null) input
  match input,expected with
  | .object i,.sentinel =>
    let t := thrownState h i
    if test = some (.throwValue (fault h),t) then some t else none
  | .primitive _,.typeError | .symbol _,.typeError =>
    if test = some (.typeError,h) then some h else none
  | _,_ => none

inductive Rejected (m : Method) (b : Body) (strict : Bool) (h : Store) : V → Exception → Store → Prop
  | getter : Failed ops h i 64 (some (fault h)) (thrownState h i) →
      Rejected m b strict h (.object i) .sentinel (thrownState h i)
  | invalid : (∀ i, v ≠ .object i) →
      runList m strict b h (.primitive .null) v = some (.typeError,h) →
      Rejected m b strict h v .typeError h

variable {m : Method} {b : Body} {strict : Bool} {h t : Store} {v : V} {expect : Exception}

theorem rejected (ok : tryInput m b strict h v expect = some t) :
    Rejected m b strict h v expect t := by
  unfold tryInput at ok
  cases v <;> cases expect <;> try cases ok
  all_goals
    dsimp only at ok
    split at ok
    · next eq =>
        cases ok
        first
        | exact .getter (failure_iff.mp eq)
        | exact .invalid (by intro i e; cases e) eq
    · cases ok

theorem Rejected.preserved (ok : Rejected m b strict h v expect t) :
    t.extra.count = h.extra.count ∧ t.extra.calls = h.extra.calls := by
  cases ok <;> exact ⟨rfl,rfl⟩

def trial (strict : Bool) (h : Store) (p : ThrowCase) : Option Store :=
  let (v,s) := p.value.setup h
  tryInput .reflect .bump strict s v p.expected

def sequence (strict : Bool) (h : Store) : List ThrowCase → Option Store
  | [] => some h
  | p::ps => do sequence strict (← trial strict h p) ps

inductive AllRejected (strict : Bool) : Store → List ThrowCase → Store → Prop where
  | done : AllRejected strict s [] s
  | next : p.value.setup a = (x,u) →
      Rejected .reflect .bump strict u x p.expected r →
      AllRejected strict r ps z → AllRejected strict a (p::ps) z

theorem rejection_trace {ps} (ok : sequence strict h ps = some t) : AllRejected strict h ps t := by
  induction ps generalizing h with
  | nil => cases ok; exact .done
  | cons p ps ih =>
    obtain ⟨s,seen,rest⟩ := Assign.bind_some_iff.mp ok
    unfold trial at seen
    cases eq : p.value.setup h with
    | mk input u =>
      rw [eq] at seen
      exact .next eq (rejected seen) (ih rest)

theorem setup_state {p : Input} {a u : Store} {x : V} (setup : p.setup a = (x,u)) :
    u.extra = a.extra := by cases p <;> cases setup <;> rfl

theorem AllRejected.unchanged {ps} (ok : AllRejected strict h ps t) :
    t.extra.count = h.extra.count ∧ t.extra.calls = h.extra.calls := by
  induction ok with
  | done => exact ⟨rfl,rfl⟩
  | next setup bad _ ih =>
    rw [ih.1,ih.2,bad.preserved.1,bad.preserved.2,setup_state setup]
    exact ⟨rfl,rfl⟩

end JsProof.Test262.ApplyEffects
