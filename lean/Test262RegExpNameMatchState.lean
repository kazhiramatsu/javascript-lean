import Test262RegExpNameMatchObserve

/-! A saved match result can be read repeatedly until the next
successful assignment. Sequencing preserves all allocations, result
identities and the complete history of lexical writes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
open Objects
open PrimitiveHome (key)

inductive Statement where
  | write (p : Expression)
  | direct (p : Expression) (e : Expect)
  | saved (e : Expect)
  deriving Lean.ToExpr

def step (name : String) (w : Store) : Statement → Option Store
  | .write p => do
    let (i,v) ← evaluate p w
    v.set name i
  | .direct p e => do
    let (i,v) ← evaluate p w
    if observe v.world i e then some v else none
  | .saved e => do
    let some (.object i) := w.env.read (.script false) (key name) | none
    if observe w.world i e then some w else none

inductive Step (strict : Bool) (name : String) (w : Store) : Statement → Store → Prop where
  | write : Evaluated strict p w i u → v.world = u.world →
      u.env.assign (.script strict) (key name) (.object i) = some v.env →
      v.env.read (.script strict) (key name) = some (.object i) → Step strict name w (.write p) v
  | direct : Evaluated strict p w i v → Observed v.world i e → Step strict name w (.direct p e) v
  | saved : w.env.read (.script strict) (key name) = some (.object i) →
      Observed w.world i e → Step strict name w (.saved e) w

theorem stepped (ok : step name w a = some v) (strict : Bool) : Step strict name w a v := by
  cases a with
  | write p =>
    rw [step] at ok
    obtain ⟨⟨_,u⟩,ran,set⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨same,put,stored⟩ := Store.assigned set strict
    exact .write (evaluated ran strict) same put stored
  | direct p e =>
    rw [step] at ok
    obtain ⟨⟨i,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next seen => cases rest;exact .direct (evaluated hit strict) (observed seen)
    next => cases rest
  | saved e =>
    rw [step] at ok
    split at ok
    next i read =>
      split at ok
      next seen =>
        cases ok
        exact .saved ((read_mode _ _ strict).trans read) (observed seen)
      next => cases ok
    next => cases ok

def execute (name : String) : List Statement → Store → Option Store
  | [],w => some w
  | a :: rest,w => (step name w a).bind (execute name rest)

inductive Executed (strict : Bool) (name : String) : List Statement → Store → Store → Prop where
  | nil : Executed strict name [] w w
  | cons : Step strict name w a u → Executed strict name rest u v →
      Executed strict name (a :: rest) w v

theorem executed (ok : execute name rows w = some v) (strict : Bool) :
    Executed strict name rows w v := by
  induction rows generalizing w with
  | nil => cases ok;exact .nil
  | cons a rows ih =>
    rw [execute] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first strict) (ih rest)

theorem continue_after (ok : execute name xs w = some u) (ys : List Statement) :
    execute name (xs ++ ys) w = execute name ys u := by
  induction xs generalizing w with
  | nil => cases ok;rfl
  | cons a xs ih =>
    rw [execute] at ok
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    rw [List.cons_append,execute,first]
    exact ih rest

structure Program where
  header : Header
  body : List Statement
  deriving Lean.ToExpr

def check (p : Program) :=
  ((beginScript p.header).bind (execute p.header.result p.body)).isSome

def Verified (strict : Bool) (p : Program) :=
  ∃ start finish, Initialized strict p.header start ∧
    Executed strict p.header.result p.body start finish

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check] at ok
  cases first : beginScript p.header with
  | none => rw [first] at ok;cases ok
  | some w =>
    rw [first,Option.bind_some] at ok
    cases ran : execute p.header.result p.body w with
    | none => rw [ran] at ok;cases ok
    | some out => exact ⟨w,out,initialized first strict,executed ran strict⟩

end JsProof.Test262.RegExpNameMatch
