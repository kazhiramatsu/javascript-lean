import Test262AsyncRelationBrandCall

/-!
NewPromiseResolveThenableJob carries a promise as its argument. No promise is fulfilled with another promise. Its later call to then creates a separate, ignored capability. All three outer reactions are registered before the first resumed lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open AsyncPrivateCall (Ledger Role Task Stage undef complete finish)
open Async (Outcome)
open Objects (ObjectId)

inductive Order where
  | invoke (who : Role) (receiver : ObjectId)
  | settle (target : Nat) (response : Outcome)
  | offer (target inner : Nat)
  | attach (target inner : Nat)

def offer (target inner : Nat) : Async.Job Task :=
  (.assimilate target,.fulfilled (.promise inner))

def applyOrder (s : Ledger) : Order → Option Ledger
  | .invoke who id => start who id s
  | .settle target r => complete s target r
  | .offer target inner => do
    guard (inner ≠ target)
    let .pending _ ← s.lookup target | none
    pure {s with queue := s.queue ++ [offer target inner]}
  | .attach target inner => do
    guard (inner ≠ target)
    s.alloc.subscribe inner (.forward target s.fresh)

def issue (s : Ledger) : List Order → Option Ledger
  | [] => some s
  | order::orders => do issue (← applyOrder s order) orders

theorem issued {s t orders} (ok : issue s orders = some t) : Async.Local s t := by
  induction orders generalizing s with
  | nil => cases ok; exact Async.Local.refl _
  | cons order orders ih =>
    obtain ⟨u,step,tail⟩ := AsyncEdge.bind_some ok
    refine Async.Local.trans ?_ (ih tail)
    cases order with
    | invoke who id =>
      obtain ⟨_,act,_,_,_,_,localStep⟩ := started who id s
      rw [applyOrder,act] at step
      cases step
      exact localStep
    | settle id r =>
      obtain ⟨promise,_,res⟩ := AsyncEdge.bind_some step
      cases promise with
      | pending => exact Async.Local.settle res
      | settled => cases res
    | offer target inner =>
      obtain ⟨_,_,step⟩ := AsyncEdge.bind_some step
      obtain ⟨promise,_,step⟩ := AsyncEdge.bind_some step
      cases promise <;> cases step
      exact ⟨_,rfl,Async.Change.unchanged (Nat.le_refl _) (fun _ _ => rfl)⟩
    | attach target inner =>
      obtain ⟨_,_,step⟩ := AsyncEdge.bind_some step
      exact (Async.Local.alloc s).trans (Async.Local.subscribe step)

structure Observation where
  scope : Scope
  checks : List Bool := []
  reports : List Outcome := []

abbrev World := AsyncEdge.World Task Observation

def launch (p : Program) : Option World := do
  let (owner,h) ← RelationBrand.install Classes.empty "C" .field "isNameIn" false
  let (id,s) ← prepare ⟨h,owner⟩ p.first
  let u ← start .first id {}
  let v ← u.alloc.subscribe 0 (.compare .first 0 u.fresh)
  let w ← v.alloc.subscribe u.fresh (.compare .second u.fresh v.fresh)
  pure ⟨{scope := s},← finish w v.fresh⟩

theorem launched {p w} (ok : launch p = some w) :
    (∃ owner h id,
      RelationBrand.Installed Classes.empty "C" .field "isNameIn" false owner h ∧
      Ready ⟨h,owner⟩ p.first id w.data.scope ∧
      w.tasks.queue = [(.unwrap .first 0,.fulfilled (.object id))]) ∧
    w.tasks.fresh = 5 ∧ w.tasks.lookup 0 = some (.pending [.compare .first 0 2]) ∧
    w.tasks.lookup 2 = some (.pending [.compare .second 2 3]) ∧
    w.tasks.lookup 3 = some (.pending [.report 4]) ∧
    w.data.checks = [] ∧ w.data.reports = [] := by
  obtain ⟨⟨owner,h⟩,built,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨⟨id,s⟩,made,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨u,h1,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨v,h2,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨x,h3,ok⟩ := AsyncEdge.bind_some ok
  obtain ⟨y,h4,ok⟩ := AsyncEdge.bind_some ok
  cases ok
  cases h1
  cases h2
  cases h3
  cases h4
  exact ⟨⟨owner,h,id,RelationBrand.install_iff.mp built,prepare_iff.mp made,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncRelationBrand
