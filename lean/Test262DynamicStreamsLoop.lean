import Test262DynamicStreamsPull
import Test262ModuleDynamicJobs

/-!
The array literal emits all four dynamic import operations before iteration. For any finite prefix of the two successful records, the first rejected value ends the loop. The previously pushed values and the exact unconsumed suffix survive. The fourth import still completes independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open Async (Outcome)
open Objects.Assign (bind_some_iff)

structure Exit where
  output : List Datum
  completion : Outcome
  remaining : List Source
  close : Bool
  deriving Repr

-- The array is already fully evaluated. Pulling its next entry does
-- not start a new import. The rejected adapter request ends iteration
-- before the next binding or push.
def consume (x : Results) (early : Nat → Bool) (acc : List Datum) :
    List Source → Option Exit
  | [] => some ⟨acc,ModuleDynamic.returned,[],false⟩
  | src :: tail => do
    let pull ← pull acc.length (src.loaded x) (early acc.length)
    match pull.reply with
    | .fulfilled v => consume x early (acc ++ [← field x v]) tail
    | .rejected e => return ⟨acc,.rejected e,tail,pull.closing⟩

def entry : Bool → Source
  | false => .first
  | true => .second

def pick (x : Results) : Bool → Datum
  | false => x.first
  | true => x.second

theorem stops (x : Results) (early : Nat → Bool) (prefixItems : List Bool)
    (acc : List Datum) (rest : List Source) :
    consume x early acc (prefixItems.map entry ++ .bad :: rest) =
      some ⟨acc ++ prefixItems.map (pick x),.rejected x.error,rest,true⟩ := by
  induction prefixItems generalizing acc with
  | nil =>
    rw [List.map_nil,List.map_nil,List.append_nil,List.nil_append,consume]
    exact bind_some_iff.mpr ⟨_,pull_rejected _ x.error _,rfl⟩
  | cons a more ih =>
    rw [List.map_cons,List.cons_append,consume,List.map_cons]
    cases a with
    | false =>
      refine bind_some_iff.mpr ⟨_,pull_normal _ (.object 0) _ rfl,?_⟩
      have tail := ih (acc ++ [x.first])
      rw [List.append_assoc] at tail
      exact tail
    | true =>
      refine bind_some_iff.mpr ⟨_,pull_normal _ (.object 1) _ rfl,?_⟩
      have tail := ih (acc ++ [x.second])
      rw [List.append_assoc] at tail
      exact tail

def eager : List Source := [.first,.second,.bad,.first]

def stopped (x : Results) : Exit := ⟨[x.first,x.second],.rejected x.error,[.first],true⟩

theorem ignored (x : Results) (early : Nat → Bool) :
    consume x early [] eager = some (stopped x) :=
  stops x early [false,true] [] [.first]

-- The unpulled fourth import has no subscriber. Its successful
-- namespace publication does not enqueue a user callback or rejection.
theorem last_fulfilled (x : Results) :
    ∃ t, ({} : Engine).alloc.settle 0 (Source.first.loaded x) = some t ∧
      t.queue = [] ∧ t.unhandled = [] ∧ t.lookup 0 = some (.settled (.fulfilled (.object 0))) :=
  ⟨_,rfl,rfl,rfl,rfl⟩

def issue (p : Paths) (s : DynamicActive.Batch) : List Source → Option DynamicActive.Batch
  | [] => some s
  | a :: as => do
    let (_,u) ← literal (a.path p) s
    issue p u as

def packet (path : Text) (i : Nat) : DynamicActive.Request :=
  ⟨i,.literal path,path,[]⟩

theorem issued (p : Paths) :
    ∃ s, issue p {} eager = some s ∧ s.tasks.fresh = 4 ∧
      s.requests = [packet p.first 0,packet p.second 1,packet p.last 2,packet p.first 3] ∧
      s.tasks.lookup 0 = some (.pending []) ∧ s.tasks.lookup 1 = some (.pending []) ∧
      s.tasks.lookup 2 = some (.pending []) ∧ s.tasks.lookup 3 = some (.pending []) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DynamicStreams
