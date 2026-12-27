import Test262AsyncParamsEnvironment

/-! IteratorBindingInitialization for a finite list of plain parameters.
    Argument expressions have already run in the caller environment. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams

def choose (p : Param) (v : Option Async.Value) : Option Default :=
  if missing v then p.init else none

def computed (g : Globals) (names : List String) (w : World)
    (p : Param) (v : Option Async.Value) : Result :=
  match choose p v with
  | some init => runDefault g names w init
  | none => .ok (supplied v)

theorem evaluated_iff (p : Param) (v : Option Async.Value) (init : Default) :
    choose p v = some init ↔ p.init = some init ∧ (v = none ∨ v = some Async.undef) := by
  rw [choose,← missing_iff]
  cases missing v with
  | true => exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩
  | false =>
    constructor
    · intro h; cases h
    · intro h; cases h.2

theorem supplied_exact (g : Globals) (names : List String) (w : World)
    (p : Param) (v : Async.Value) (ok : v ≠ Async.undef) :
    choose p (some v) = none ∧ computed g names w p (some v) = .ok v := by
  have neg : ¬ missing (some v) = true := by
    intro h
    rcases (missing_iff _).mp h with (h|h)
    · cases h
    · exact ok (Option.some.inj h)
  have unused : choose p (some v) = none := by rw [choose,ite_eq_right neg]
  exact ⟨unused,by rw [computed,unused]; rfl⟩

theorem undefined_same (g : Globals) (names : List String) (w : World) (p : Param) :
    computed g names w p none = computed g names w p (some Async.undef) := rfl

theorem default_value {g : Globals} {names : List String} {w : World} {p : Param}
    {v : Option Async.Value} {init : Default} (selected : choose p v = some init) :
    computed g names w p v = runDefault g names w init := by rw [computed,selected]

theorem tdz {g : Globals} {names : List String} {w : World} {p : Param}
    {v : Option Async.Value} {x : String} (d : choose p v = some (.term (.read x)))
    (pending : find x w.assigned = none) (declared : names.contains x = true) :
    computed g names w p v = .error .reference := by
  rw [default_value d]
  exact uninitialized pending declared g

structure Attempt where
  name : String
  actual : Option Async.Value
  selected : Option Default
  answer : Result

def Attempt.increment (a : Attempt) : Option String :=
  match a.selected with
  | some (.increment x) => some x
  | _ => none

def attempt (g : Globals) (names : List String) (w : World)
    (p : Param) (v : Option Async.Value) : Attempt :=
  ⟨p.name,v,choose p v,computed g names w p v⟩

def World.after (w : World) (a : Attempt) : World :=
  {w with writes := w.writes ++ a.increment.toList}

def World.bind (w : World) (name : String) (v : Async.Value) : World :=
  {w with assigned := (name,v)::w.assigned}

structure Binding where
  world : World
  fault : Option Fault
  history : List Attempt

def Binding.prepend (a : Attempt) (out : Binding) : Binding :=
  {out with history := a::out.history}

def instantiate (g : Globals) (names : List String) (w : World) :
    List Param → List Async.Value → Binding
  | [],_ => ⟨w,none,[]⟩
  | p::ps,vs =>
    let a := attempt g names w p vs.head?
    match a.answer with
    | .error e => ⟨w.after a,some e,[a]⟩
    | .ok v =>
      let next := (w.after a).bind p.name v
      (instantiate g names next ps vs.tail).prepend a

inductive Instantiates (g : Globals) (names : List String) :
    World → List Param → List Async.Value → Binding → Prop where
  | done {w vs} : Instantiates g names w [] vs ⟨w,none,[]⟩
  | failed {w p ps vs a e} :
    a = attempt g names w p (List.head? vs) → a.answer = .error e →
    Instantiates g names w (p::ps) vs ⟨w.after a,some e,[a]⟩
  | next {w p ps vs a v rest} :
    a = attempt g names w p (List.head? vs) → a.answer = .ok v →
    Instantiates g names ((w.after a).bind p.name v) ps vs.tail rest →
    Instantiates g names w (p::ps) vs (rest.prepend a)

theorem instantiates {g names w ps vs result} :
    Instantiates g names w ps vs result ↔ instantiate g names w ps vs = result := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | failed h e =>
      cases h
      rw [instantiate]; dsimp only; rw [e]
    | next h bound _ ih =>
      cases h
      rw [instantiate]; dsimp only; rw [bound]; dsimp only; rw [ih]
  · rintro rfl
    induction ps generalizing w vs with
    | nil => exact .done
    | cons p ps ih =>
      rw [instantiate]
      dsimp only
      cases e : (attempt g names w p vs.head?).answer with
      | error => exact .failed rfl e
      | ok => exact .next rfl e ih

end JsProof.Test262.AsyncParams
