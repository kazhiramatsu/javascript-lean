import Test262IteratorProposalRetainedRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalRetained
open Objects
open Assignment.Closing (returnKey)
open Iteration.Indexed (Step plain)
open IteratorTrace (Memory data)
open IteratorMapped (Read Literal Opened allocated opened advanced load store)
open IteratorPass (layout)
open IteratorProposalArrays (hooks)
open IteratorProposal (Method)
open IteratorProposalDirect (Invoked invoked)
open IteratorPlan (static_get)
open IteratorStream (arrayNext)
open Keyed.Constructor (nextKey doneKey valueKey)
open GeneratorMeta (key guarded)

def Observed (i : ObjectId) (h : Memory) (e : Expected) (t : Memory) :=
  Read h i nextKey (.object arrayNext) ∧
  ∃ c j w, load i h = some c ∧ Step (plain layout) ⟨h,c⟩ (j,w) ∧
    t = store i w ∧ load i t = some ⟨w.cursor.source,.value,w.cursor.index⟩ ∧
    Read t j doneKey (.primitive (.flag e.done)) ∧ Read t j valueKey e.value

theorem observed {i h e t} (ok : one i h e = some t) : Observed i h e t := by
  unfold one at ok
  obtain ⟨_,lookup,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨status,g⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,fields,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      obtain ⟨c,id,w,read,step,eq,after⟩ := advanced ran
      cases eq
      obtain ⟨done,value⟩ := of_decide_eq_true (guarded fields)
      exact ⟨static_get (of_decide_eq_true (guarded lookup)),c,_,w,read,step,rfl,after,
        static_get done,static_get value⟩
    | _ => cases ok
  | _ => cases ok

inductive Runs (i : ObjectId) : Memory → List Expected → Memory → Prop where
  | nil : Runs i h [] h
  | cons : Observed i h e t → Runs i t es u → Runs i h (e::es) u

theorem ran {i h es u} (ok : run i h es = some u) : Runs i h es u := by
  induction es generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (observed one) (ih rest)

def Verified (p : Program) :=
  ∃ a h b t u z, Literal IteratorProposal.initial p.numbers a h ∧
    Opened h a none b t ∧ Search t b.source returnKey t.nodes.length none ∧
    Read t b.source (key "includes") (.object Method.includes.id) ∧
    Invoked (hooks b.source) t (.object b.source) false p.args (.normal (.primitive (.flag p.result)),u) ∧
    (data u).invalid = false ∧ Search u b.source returnKey u.nodes.length none ∧ Runs b.source u p.next z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : execute p with
  | none => rw [hit] at ok; cases ok
  | some z =>
    unfold execute at hit
    obtain ⟨⟨a,h⟩,made,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨b,t⟩,acquired,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨prior,absent,hit⟩ := Assign.bind_some_iff.mp hit
    cases prior with
    | some => cases hit
    | none =>
      obtain ⟨_,got,hit⟩ := Assign.bind_some_iff.mp hit
      obtain ⟨⟨status,u⟩,call,hit⟩ := Assign.bind_some_iff.mp hit
      cases status with
      | normal v =>
        cases v with
        | primitive d =>
          cases d <;> try cases hit
          obtain ⟨_,valid,hit⟩ := Assign.bind_some_iff.mp hit
          obtain ⟨last,after,hit⟩ := Assign.bind_some_iff.mp hit
          cases last with
          | some => cases hit
          | none =>
            obtain ⟨kept,answer⟩ := of_decide_eq_true (guarded valid)
            rw [answer] at call
            exact ⟨a,h,b,t,u,z,allocated made,opened acquired,search_iff.mpr absent,
              static_get (of_decide_eq_true (guarded got)),invoked call,kept,search_iff.mpr after,ran hit⟩
        | _ => cases hit
      | _ => cases hit

end JsProof.Test262.IteratorProposalRetained
