import FlowAsyncPromiseMixedSeed

/-! Carry the dynamic reaction table along the input expressions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

def one (rules : Rules) (x : Input) : Code (Async.Value × Rules) :=
  (start x.seed).bind fun v =>
    match v with
    | .promise id => (subscribe rules id x.seed x.link).bind fun p =>
      (wrapAgain p.1 x.wrap).bind fun u => .done (u,p.2)
    | _ => .blocked "a promise seed is required"

theorem one_eq (rules : Rules) (x : Input) (s : State) :
    effect (one rules x) s = (evaluate s rules x).map paired := by
  rw [one,Flow.Linear.sequence,start_eq,evaluate]
  cases source s x.seed with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    cases v with
    | promise id =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,subscribe_eq]
      cases register t rules id x.seed x.link with
      | none => rfl
      | some p =>
        obtain ⟨j,table,u⟩ := p
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map,paired]
        rw [Flow.Linear.sequence,wrap_eq,wrapped]
        rfl
    | _ => rfl

def many (rules : Rules) : List Input → Code (List Async.Value × Rules)
  | [] => .done ([],rules)
  | x::xs => (one rules x).bind fun p =>
    (many p.2 xs).bind fun q => .done (p.1::q.1,q.2)

theorem many_eq (rules : Rules) (xs : List Input) (s : State) :
    effect (many rules xs) s = (inputs s rules xs).map paired := by
  induction xs generalizing rules s with
  | nil => rfl
  | cons x xs ih =>
    rw [many,Flow.Linear.sequence,one_eq,inputs]
    cases evaluate s rules x with
    | none => rfl
    | some p =>
      obtain ⟨v,table,u⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map,paired]
      rw [Flow.Linear.sequence,ih]
      cases inputs u table xs with
      | none => rfl
      | some q => obtain ⟨vs,table',w⟩ := q; rfl

theorem many_iff {r q : Rules} {xs : List Input} {vs : List Async.Value} {s t : State} :
    Flow.Runs machine (many r xs) s (vs,q) t ↔ inputs s r xs = some (vs,q,t) := by
  rw [Flow.Linear.runs_iff,many_eq]
  cases inputs s r xs with
  | none => constructor <;> intro h <;> cases h
  | some p =>
    obtain ⟨ws,rs,u⟩ := p
    constructor <;> intro h <;> cases h <;> rfl

theorem append {s t u : State} {xs ys : List Input} {vs ws : List Async.Value}
    {r q p : Rules}
    (a : Flow.Runs machine (many r xs) s (vs,q) t)
    (b : Flow.Runs machine (many q ys) t (ws,p) u) :
    Flow.Runs machine (many r (xs++ys)) s (vs++ws,p) u := by
  rw [many_iff] at a b ⊢
  induction xs generalizing s r vs with
  | nil => cases a; exact b
  | cons x xs ih =>
    rw [List.cons_append,inputs]
    rw [inputs] at a
    obtain ⟨⟨v,r',s'⟩,first,a⟩ := Async.bind_some a
    obtain ⟨⟨tail,r'',t'⟩,rest,a⟩ := Async.bind_some a
    cases a
    rw [first]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [ih rest]
    rfl

end JsProof.Test262.AsyncPromiseMixedComposition
