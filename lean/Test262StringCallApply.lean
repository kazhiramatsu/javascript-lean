import Test262StringCallArgument

/-! Evaluation of member references precedes argument evaluation.
The method body receives the original receiver. Any next call in a
chain starts in the preceding call's final heap. Dynamic lastIndexOf
inputs must satisfy the 2025 StringLastIndexOf length precondition. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCalls
open Objects
open Values (Datum Text)
open StringScripts (World State Eval)

def hasRoom : List Strings.Event → Bool
  | .text _ (.normal s) :: .text _ (.normal q) :: _ => decide (q.length ≤ s.length)
  | _ => false

def Room (events : List Strings.Event) := ∃ r v s q tail,
  events = .text r (.normal s) :: .text v (.normal q) :: tail ∧ StringSearch.SafeStart s q

theorem has_room (ok : hasRoom events = true) : Room events := by
  unfold hasRoom at ok
  split at ok
  next => exact ⟨_,_,_,_,_,rfl,Strings.Search.lastStart_valid (of_decide_eq_true ok)⟩
  next => cases ok

def lastMethod := Method.search .lastIndexOf

structure Link where
  method : Method
  arguments : List Input
  deriving Repr, Lean.ToExpr

def Link.run (x : Link) (r : Objects.Value) : Eval Datum := fun h => do
  let (.normal fn,t) ← lookup h r x.method | none
  if fn = x.method.value then
    let (vs,u) ← args x.arguments t
    let out ← (x.method.plan r vs).run ops u
    let .normal d := out.result | none
    if x.method = lastMethod then
      if hasRoom out.events then return (d,out.heap) else none
    else return (d,out.heap)
  else none

def Applied (x : Link) (r : Objects.Value) (h : World) (d : Datum) (final : World) :=
  ∃ t vs u out, Lookup h x.method r t ∧ Arguments x.arguments t vs u ∧
    Strings.Executes ops u (x.method.plan r vs) out ∧
    Strings.Effects ops u out.events out.result out.heap ∧
    out.result = .normal d ∧ final = out.heap ∧ (x.method = lastMethod → Room out.events)

theorem applied (ok : Link.run x r h = some (d,t)) : Applied x r h d t := by
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next fn a =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨⟨vs,b⟩,argv,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨trace,ran,done⟩ := Assign.bind_some_iff.mp rest
      have exec := Strings.run_iff.mp ran
      refine ⟨a,vs,b,trace,looked read,evaluated argv,exec,Strings.effects exec,?_⟩
      split at done
      next v normal =>
        split at done
        next =>
          split at done
          next room => cases done;exact ⟨normal,rfl,fun _ => has_room room⟩
          next => cases done
        next notLast => cases done;exact ⟨normal,rfl,fun yes => False.elim (notLast yes)⟩
      next => cases done
    next => cases rest
  next => cases rest

def follow (v : Datum) : List Link → Eval Datum
  | [] => fun h => some (v,h)
  | x :: xs => fun h => do
    let (d,t) ← x.run (.primitive v) h
    follow d xs t

inductive Follows : Datum → List Link → World → Datum → World → Prop where
  | done : Follows v [] h v h
  | more : Applied x (.primitive v) h d t → Follows d xs t final u →
      Follows v (x :: xs) h final u

theorem followed (ok : follow v xs h = some (d,u)) : Follows v xs h d u := by
  induction xs generalizing h v with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨⟨first,t⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (applied step) (ih rest)

structure Chain where
  target : Input
  first : Link
  rest : List Link
  deriving Repr, Lean.ToExpr

def Chain.run (c : Chain) : Eval Datum := fun h => do
  let (r,t) ← c.target.eval h
  let (v,u) ← c.first.run r t
  follow v c.rest u

def Called (c : Chain) (h : World) (d : Datum) (final : World) :=
  ∃ r t v u, c.target.eval h = some (r,t) ∧ Applied c.first r t v u ∧ Follows v c.rest u d final

theorem called (ok : Chain.run c h = some (d,t)) : Called c h d t := by
  obtain ⟨⟨r,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,w⟩,step,tail⟩ := Assign.bind_some_iff.mp rest
  exact ⟨r,u,v,w,first,applied step,followed tail⟩

end JsProof.Test262.StringCalls
