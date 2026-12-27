import Test262StringMutationSet

/-! A sequence can borrow, delete, construct, bind aliases and
compare observations at any later point in the same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation
open Objects
open StringScripts (World)
open StringCalls (remember)
open Values (Datum Text)

inductive Expected where
  | text (units : Text)
  | name (id : String)
  deriving Lean.ToExpr

def Expected.eval (h : World) : Expected → Option Text
  | .text s => some s
  | .name n => do
    let .primitive (.text s) ← h.extra.read n | none
    return s

inductive Query where
  | constructorIsString
  | compareText (strict equal : Bool) (s : Text)
  | parent (ancestor : Source)
  | property (k : Key) (expected : Datum)
  | stringCall (strict equal : Bool) (rhs : Expected)
  deriving Lean.ToExpr

def holds (h : World) (v : Objects.Value) : Query → Option World
  | .constructorIsString => StringCreation.observe h v .constructorIsString
  | .compareText strict equal s => StringCreation.observe h v (.compareText strict equal s)
  | .parent ancestor => do
    let .object i := v | none
    let (.object j,t) ← reference h ancestor | none
    guard (← Lineage.contains t i j)
    return t
  | .property k d => do
    let .object i := v | none
    let (.primitive actual,t) ← read h i k | none
    guard (Harness.strict actual d)
    return t
  | .stringCall strict equal rhs => do
    let .object i := v | none
    let (.normal raw,t) ← toStringAt h i | none
    let s ← rhs.eval t
    StringCreation.observe t raw (.compareText strict equal s)

theorem chain (ok : holds h (.object i) (.parent base) = some t) :
    ∃ j, reference h base = some (.object j,t) ∧ Reach t i j ∧
      Lineage.isPrototypeOf StringCreation.boxes t (.object j) (.object i) =
        some (.normal true,t) := by
  obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive | symbol => cases rest
  | object j =>
    obtain ⟨b,hit,last⟩ := Assign.bind_some_iff.mp rest
    cases b <;> cases last
    have test := Lineage.object_test StringCreation.boxes hit
    exact ⟨j,first,test.2.mp rfl,test.1⟩

theorem by_property (ok : holds h (.object i) (.property k d) = some t) :
    ∃ raw, Get StringScripts.getter h i k (.object i) 3 (.normal (.primitive raw),t) ∧
      Harness.strict raw d = true := by
  obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object | symbol => cases rest
  | primitive actual =>
    dsimp only at rest
    cases eq : Harness.strict actual d <;> rw [eq] at rest <;> cases rest
    exact ⟨actual,read_iff.mp first,eq⟩

theorem string_call {rhs : Expected} (ok : holds h (.object i) (.stringCall strict equal rhs) = some t) :
    ∃ raw u s, toStringAt h i = some (.normal raw,u) ∧ rhs.eval u = some s ∧
      StringCreation.observe u raw (.compareText strict equal s) = some t := by
  obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | throwValue | typeError => cases rest
  | normal actual =>
    obtain ⟨s,value,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨actual,u,s,first,value,done⟩

inductive Action where
  | alias (name : String)
  | construct (name : String) (base : Source) (argument : Datum)
  | literal (name : String) (s : Text)
  | write (base : Source) (k : Key) (v : Right)
  | remove
  | test (base : Source) (q : Query)
  deriving Lean.ToExpr

abbrev Program := List Action

def step (h : World) : Action → Option World
  | .alias n => (aliasValue h).map (fun p => remember n p.1 p.2)
  | .construct n base d => (construct h base d).map (fun p => remember n p.1 p.2)
  | .literal n s => some (remember n (.primitive (.text s)) h)
  | .write b k v => write h b k v
  | .remove => remove h
  | .test b q => (reference h b).bind (fun p => holds p.2 p.1 q)

inductive Step (h : World) : Action → World → Prop where
  | alias : aliasValue h = some (v,t) → Step h (.alias n) (remember n v t)
  | construct : Constructed h b d v t → Step h (.construct n b d) (remember n v t)
  | literal : Step h (.literal n s) (remember n (.primitive (.text s)) h)
  | write : Wrote h b k v t → Step h (.write b k v) t
  | remove : Removed h t → Step h .remove t
  | test : reference h base = some (v,t) → holds t v q = some u → Step h (.test base q) u

theorem step_iff : step h x = some t ↔ Step h x t := by
  constructor
  · intro ok
    cases x with
    | alias => obtain ⟨⟨v,u⟩,hit,rfl⟩ := Assign.map_some ok;exact .alias hit
    | construct =>
      obtain ⟨⟨v,u⟩,hit,rfl⟩ := Assign.map_some ok
      exact .construct (construct_iff.mp hit)
    | literal => cases ok;exact .literal
    | write => exact .write (write_iff.mp ok)
    | remove => exact .remove (remove_iff.mp ok)
    | test =>
      obtain ⟨⟨v,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
      exact .test hit rest
  · intro movement
    cases movement with
    | alias hit => rw [step,hit];rfl
    | construct hit => rw [step,construct_iff.mpr hit];rfl
    | literal => rfl
    | write hit => exact write_iff.mpr hit
    | remove hit => exact remove_iff.mpr hit
    | test got hit => rw [step,got];exact hit

def execute (h : World) : Program → Option World
  | [] => some h
  | a :: xs => (step h a).bind fun t => execute t xs

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h a t → Runs t xs u → Runs h (a :: xs) u

theorem execute_iff : execute h p = some t ↔ Runs h p t := by
  constructor
  · intro ok
    induction p generalizing h with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
      exact .cons (step_iff.mp hit) (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => rw [execute,step_iff.mpr first];exact ih

def Verified (p : Program) := ∃ h, Runs StringCreation.initial p h
def check (p : Program) := (execute StringCreation.initial p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute StringCreation.initial p with
  | none => rw [check,hit] at ok;cases ok
  | some t => exact ⟨t,execute_iff.mp hit⟩

end JsProof.Test262.StringMutation
