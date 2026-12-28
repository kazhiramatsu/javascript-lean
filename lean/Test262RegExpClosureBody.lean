import Test262RegExpClosureValue

/-! Commands inside closed functions. Counter updates require exact
nonnegative inputs, and a conditional throw stops before any following
store. Method bodies may disable writes to lastIndex by changing an
actual descriptor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open Values (Datum)
open StringScripts (World State getter raiseError)
open RegExpMatchReject (put written)

inductive Action where
  | assign (name : String) (value : Term)
  | store (base : Base) (key : Key) (value : Term)
  | bump (name : String)
  | disable (name : String)
  | failIf (name : String) (x : Datum)
  deriving Lean.ToExpr

inductive Exit where
  | give (v : Term)
  | raise
  deriving Lean.ToExpr

structure Body where
  actions : List Action
  result : Exit
  deriving Lean.ToExpr

abbrev Completion := Objects.Completion Objects.Value
abbrev Reply := Outcome State Objects.Value
def unit (h : World) : Reply := (.normal .undef,h)

def action (a : Activation) (h : World) : Action → Option Reply
  | .assign name x => do
    let _ ← localVar h name
    let (v,t) ← term a h x
    return unit (write t name v)
  | .store base k x => do
    let i ← base.id a h
    let (v,t) ← term a h x
    return unit (← put t i k v)
  | .bump name => do return unit (← increment h name)
  | .disable name => do
    let i ← Base.id a h (.named name)
    return unit (← RegExpCursor.lock h i)
  | .failIf name d => do
    let .primitive v ← localVar h name | none
    return if Harness.strict v d then raiseError h else unit h

inductive Acted (a : Activation) (h : World) : Action → Reply → Prop where
  | assign : localVar h name = some old → term a h x = some (v,t) →
      localVar (write t name v) name = some v →
      Acted a h (.assign name x) (unit (write t name v))
  | store : base.id a h = some i → term a h x = some (v,t) →
      Objects.Set getter t i k v (.object i) 3 (.normal true,u) →
      Acted a h (.store base k x) (unit u)
  | bump : increment h name = some t → Acted a h (.bump name) (unit t)
  | disable : Base.id a h (.named name) = some i → RegExpCursor.Locked h i t →
      Acted a h (.disable name) (unit t)
  | failIf : localVar h name = some (.primitive v) →
      Acted a h (.failIf name d) (if Harness.strict v d then raiseError h else unit h)

theorem acted (ok : action a h x = some out) : Acted a h x out := by
  cases x with
  | assign name value =>
    rw [action] at ok
    obtain ⟨old,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,rhs,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .assign read rhs (read_back _ _ _)
  | store base k value =>
    rw [action] at ok
    obtain ⟨i,obj,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,rhs,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done;exact .store obj rhs (written set)
  | bump name =>
    rw [action] at ok
    obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .bump hit
  | disable name =>
    rw [action] at ok
    obtain ⟨i,obj,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,bad,done⟩ := Assign.bind_some_iff.mp rest
    cases done;exact .disable obj (RegExpCursor.locked bad)
  | failIf name d =>
    rw [action] at ok
    obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive => cases done;exact .failIf read
    | object | symbol => cases done

def finish (a : Activation) (h : World) : Exit → Option Reply
  | .give x => do
    let (v,t) ← term a h x
    return (.normal v,t)
  | .raise => some (raiseError h)

def execute (a : Activation) (e : Exit) : World → List Action → Option Reply
  | h,[] => finish a h e
  | h,x :: rest => Outcome.after (action a h x) fun _ t => execute a e t rest

inductive Executed (a : Activation) (e : Exit) : World → List Action → Reply → Prop where
  | nil : finish a h e = some out → Executed a e h [] out
  | next : Acted a h x (.normal v,t) → Executed a e t rest out → Executed a e h (x :: rest) out
  | raised : Acted a h x (.throwValue v,t) → Executed a e h (x :: rest) (.throwValue v,t)
  | failed : Acted a h x (.typeError,t) → Executed a e h (x :: rest) (.typeError,t)

theorem executed (ok : execute a e h xs = some out) : Executed a e h xs out := by
  induction xs generalizing h with
  | nil => exact .nil ok
  | cons x xs ih =>
    rw [execute,Outcome.after] at ok
    obtain ⟨⟨c,t⟩,first,done⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal => exact .next (acted first) (ih done)
    | throwValue => cases done;exact .raised (acted first)
    | typeError => cases done;exact .failed (acted first)

end JsProof.Test262.RegExpClosures
