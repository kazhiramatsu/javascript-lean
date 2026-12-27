import Test262AsyncParamsCall

/-!
Lookup of an uninitialized formal is intentional. A reference outside
the checked environment, a duplicate binding, or an increment through
a shadowed name is not allowed. Variable counts stay in the exactly
representable integer range of binary64.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams

structure Scope where
  globals : Globals
  names : List String

def Scope.visible (env : Scope) (x : String) : Bool :=
  env.names.contains x || (globalAt env.globals x).isSome

def Scope.readable (env : Scope) : Term → Bool
  | .read x => env.visible x
  | _ => true

def Scope.counter (env : Scope) (x : String) : Bool :=
  !env.names.contains x && decide (globalAt env.globals x = some .counter)

def Scope.admits (env : Scope) : Option Default → Bool
  | none | some .throwing => true
  | some (.term value) => env.readable value
  | some (.increment x) => env.counter x

def Program.outer (p : Program) : Scope := ⟨p.globals,[]⟩
def Program.inside (p : Program) : Scope := ⟨p.globals,p.definition.names⟩

def Program.bounds (p : Program) : Bool :=
  decide (p.definition.params.length ≤ 2^53) &&
  decide (p.expectedCount ≤ 2^53) &&
  p.effects.all fun item => decide (item.2 ≤ 2^53)

def Program.valid (p : Program) : Bool :=
  p.bounds &&
  decide p.definition.names.Nodup &&
  p.args.all p.outer.readable &&
  p.definition.params.all (fun item => p.inside.admits item.init) &&
  p.definition.checks.all (fun item =>
    p.inside.visible item.name && p.inside.readable item.expected) &&
  p.effects.all (fun e => match e.1 with
    | .length => true
    | .global name => p.outer.counter name)

def readProgram (ts : Tokens) : Option Program := do
  let p ← Read.script ts
  guard p.valid
  return p

theorem readProgram_iff {ts : Tokens} {p : Program} :
    readProgram ts = some p ↔ Read.script ts = some p ∧ p.valid = true := by
  rw [readProgram]
  cases Read.script ts with
  | none =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | some q =>
    dsimp only [Bind.bind,Option.bind]
    cases good : q.valid with
    | false =>
      constructor
      · intro h; cases h
      · rintro ⟨eq,ok⟩; cases eq; rw [good] at ok; cases ok
    | true =>
      constructor
      · intro h; cases h; exact ⟨rfl,good⟩
      · intro h; exact h.1

theorem valid_bounds {p : Program} (h : p.valid = true) :
    p.bounds = true ∧ p.definition.names.Nodup ∧ p.args.all p.outer.readable = true := by
  rw [Program.valid] at h
  obtain ⟨h,_⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h,_⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h,_⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h,inputs⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨size,unique⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨size,of_decide_eq_true unique,inputs⟩

theorem valid_names {p : Program} (h : p.valid = true) :
    p.definition.params.length ≤ 2^53 ∧ p.definition.names.Nodup := by
  obtain ⟨size,unique,_⟩ := valid_bounds h
  rw [Program.bounds] at size
  obtain ⟨size,_⟩ := (Bool.and_eq_true _ _).mp size
  obtain ⟨size,_⟩ := (Bool.and_eq_true _ _).mp size
  exact ⟨of_decide_eq_true size,unique⟩

theorem shadowed_increment {env : Scope} {x : String}
    (bound : env.names.contains x = true) :
    env.admits (some (.increment x)) = false := by
  rw [Scope.admits,Scope.counter,bound]
  rfl

end JsProof.Test262.AsyncParams
