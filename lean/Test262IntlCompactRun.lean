import Test262IntlCompactRead
import Test262IntlCompactNumber
import ObjectIntlCompactRun
import Test262IntlExponentOutput

/-!
An explicit list of constructions, each with one or more arguments.
For each call, require a successful decimal derivation before comparing
its result. No skipped calls or unconsumed expectations are permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCompact
open Values Objects


open Intl.Compact
open Intl.Sign (Site)
open IntlExponent (Answer answer Observed observed)

abbrev Batch := Width × List Input

def batches : Bool → List Batch
  | false => [(.short,arguments),(.long,arguments)]
  | true => arguments.flatMap fun x => [(.short,[x]),(.long,[x])]

def run (loc : Site) (parts : Bool) (w : Width) :
    List Input → List Answer → Option (List Answer)
  | [],tail => some tail
  | _::_,[] => none
  | x::xs,expected::ys => do
    let ps ← render loc w x
    guard (answer parts ps = expected)
    run loc parts w xs ys

def execute (loc : Site) (parts : Bool) : List Batch → List Answer → Bool
  | [],ys => ys.isEmpty
  | (w,xs)::bs,ys => match run loc parts w xs ys with
    | none => false
    | some zs => execute loc parts bs zs

inductive BatchCalls (loc : Site) (parts : Bool) (w : Width) :
    List Input → List Answer → List Answer → Prop where
  | done : BatchCalls loc parts w [] ys ys
  | next : Received x → Rendered loc w x ps → Observed true ps parts y →
      BatchCalls loc parts w xs ys zs → BatchCalls loc parts w (x::xs) (y::ys) zs

inductive Done (loc : Site) (parts : Bool) : List Batch → List Answer → Prop where
  | done : Done loc parts [] []
  | next : Initialized w → BatchCalls loc parts w xs ys zs →
      Done loc parts bs zs → Done loc parts ((w,xs)::bs) ys

variable {loc : Site} {parts : Bool} {w : Width} {xs : List Input}
  {bs : List Batch} {ys zs : List Answer}

theorem checked (ok : run loc parts w xs ys = some zs) : BatchCalls loc parts w xs ys zs := by
  induction xs generalizing ys with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      rw [run] at ok
      obtain ⟨ps,done,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨u,test,tail⟩ := Assign.bind_some_iff.mp more
      have actual := rendered done
      unfold guard at test
      split at test
      next eq =>
        cases eq
        exact .next (received x) actual (observed true parts _ actual.bounded) (ih tail)
      next => cases test

theorem executed (ok : execute loc parts bs ys = true) : Done loc parts bs ys := by
  induction bs generalizing ys with
  | nil => cases ys with
    | nil => exact .done
    | cons => cases ok
  | cons b bs ih =>
    obtain ⟨w,xs⟩ := b
    rw [execute] at ok
    split at ok
    next => cases ok
    next tail found => exact .next (initialized w) (checked found) (ih ok)

theorem BatchCalls.length (h : BatchCalls loc parts w xs ys zs) : ys.length = xs.length + zs.length := by
  induction h with
  | done => exact (Nat.zero_add _).symm
  | next _ _ _ _ ih => rw [List.length_cons,List.length_cons,Nat.succ_add,ih]

theorem Done.length (h : Done loc parts bs ys) : ys.length = (bs.flatMap Prod.snd).length := by
  induction h with
  | done => rfl
  | next _ chunk _ ih => rw [chunk.length,ih,List.flatMap_cons,List.length_append]

def verify (p : Program) := execute p.locale p.parts (batches p.parts) p.expected

structure Passed (p : Program) : Prop where
  order : Done p.locale p.parts (batches p.parts) p.expected
  count : p.expected.length = 26
  made : (batches p.parts).length = if p.parts then 26 else 2

theorem verified {p} (ok : verify p = true) : Passed p := by
  have order : Done p.locale p.parts (batches p.parts) p.expected := executed ok
  refine ⟨order,order.length.trans ?_,?_⟩
  · cases p.parts <;> rfl
  · cases p.parts <;> rfl

end JsProof.Test262.IntlCompact
