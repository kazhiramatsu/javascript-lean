import Test262PromiseFlowQueue

/-!
The three promises have distinct identities. The current, next and afterNext variables are modeled by successive tails of their initial list. A resolve wrapper forwards to the native mechanism. An own then method observes the supplied functions and never forwards them or queues a reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open Values
open AsyncPromiseIter (Ledger)
open AsyncPromiseDispatch (Argument Frame Owner Handler handlers accepted)

def typeName (fn : Handler) : Text :=
  (JsProof.bytes fn.typeOf).map Char.toNat

def resolving (i : Nat) : Frame Owner Argument :=
  ⟨.resolve,.native,[.promise i]⟩

def invokeFrame (op : Comb) (i : Nat) : Frame Nat Handler :=
  ⟨.andThen,i,handlers op⟩

def Probe.tests (p : Probe) (op : Comb) (i : Nat) : List Bool :=
  match p with
  | .resolve n =>
    let call := resolving i
    [call.args.length == n,call.receiver == .native]
  | .thenCall typeA sizeA typeB sizeB count =>
    let call := invokeFrame op i
    match call.args with
    | [a,b] => [typeName a == typeA,a.arity == sizeA,typeName b == typeB,b.arity == sizeB,
                 call.args.length == count]
    | _ => [false]

def Probe.thenProbe : Probe → Bool
  | .resolve _ => false
  | .thenCall .. => true

def Probe.current (p : Probe) (op : Comb) (i expected : Nat) : Bool :=
  match p with
  | .resolve _ =>
    match (resolving i).args with
    | [.promise id] => id == expected
    | _ => false
  | .thenCall .. => (invokeFrame op i).receiver == expected

theorem Probe.current_iff (p : Probe) (op : Comb) (i expected : Nat) :
    p.current op i expected = true ↔ i = expected := by
  cases p <;> exact ⟨Nat.eq_of_beq_eq_true,fun same => by cases same; exact Nat.beq_refl _⟩

def Probe.inOrder (p : Probe) (op : Comb) : List Nat → List Nat → List Bool
  | [],_ => []
  | _ :: _,[] => [false]
  | i :: is,k :: ks => p.current op i k :: (p.tests op i ++ p.inOrder op is ks)

theorem accepted_append (xs ys : List Bool) :
    accepted (xs ++ ys) = true ↔ accepted xs = true ∧ accepted ys = true := by
  induction xs with
  | nil => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | cons b xs ih =>
    rw [List.cons_append,accepted,Bool.and_eq_true,ih,accepted,Bool.and_eq_true]
    exact and_assoc.symm

theorem Probe.receivers (p : Probe) (op : Comb) (is ks : List Nat)
    (ok : accepted (p.inOrder op is ks) = true) : is = ks.take is.length := by
  induction is generalizing ks with
  | nil => simp
  | cons x xs ih =>
    cases ks with
    | nil => cases ok
    | cons y ys =>
      rw [inOrder,accepted,Bool.and_eq_true,accepted_append] at ok
      have equal := (p.current_iff op x y).mp ok.1
      cases equal
      exact congrArg (List.cons x) (ih ys ok.2.2)

def pending : Ledger := reserve.alloc.alloc.alloc

def orderedLedger (op : Comb) (probe : Probe) (args : List Argument) : Option Ledger := do
  if probe.thenProbe then return pending
  let (_,c) ← register op false pending args
  return c.ledger

def orderedRun (op : Comb) (p : Probe) (ids : List Nat) : Option Report := do
  let args := ids.map Argument.promise
  let world ← orderedLedger op p args
  return {trace := startTrace false ++ visits p.thenProbe 0 args, native := true, world := world,
          checks := p.inOrder op ids [1,2,3]}

theorem order_receivers {op : Comb} {p : Probe} {ids : List Nat} {r : Report}
    (run : orderedRun op p ids = some r) (ok : accepted r.checks = true) :
    ids = [1,2,3].take ids.length ∧ writes .calls r.trace = ids.length := by
  unfold orderedRun at run
  obtain ⟨w,_,eq⟩ := Async.bind_some run
  cases eq
  refine ⟨p.receivers op ids _ ok,?_⟩
  have n := (visit_counts false p.thenProbe (ids.map Argument.promise)).2
  exact n.trans (List.length_map (f := Argument.promise))

theorem order_override (op : Comb) (a b : Text) (x y n : Nat) (args : List Argument) :
    orderedLedger op (.thenCall a x b y n) args = some pending ∧
    pending.lookup 0 = some (.pending []) ∧ pending.queue = [] := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.PromiseFlow
