import Test262TemporalConstructorInfinityTable

/-!
The for-of traversal uses the actual length and index reads and finishes with a length read. Destructuring binds each row's description and arrays. A fresh log is used in every iteration and its expected array remains available after the exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}
open TemporalTypes (Available)
open TemporalStringPrecision (Bound bound)
variable {a d : ObjectId} {ns : List Row}

def RunRow (strict : Bool) (r : Realm) (sym : SymbolId) (f : Family) (row : Row)
    (ref : V) (w t : World S) :=
  ∃ i a d args log u, ref = .object i ∧ Available w i 3 0 (cells row a d) ∧
    Captured w row.factories args ∧ Available w a args.length 0 args ∧
    Bound strict "description" (desc row) ∧ Bound strict "args" (.object a) ∧
    Bound strict "expected" (.object d) ∧ TemporalTypes.Literal r w [] log u ∧
    Bound strict "actual" (.object log) ∧
    Call strict r sym f true row.factories row.expected u t ∧
    Available t d (wanted row).length 0 (wanted row)

theorem runRow (strict : Bool) (ctx : Context r sym f w) (ok : trial f row = true)
    (ready : Visible w row v) : ∃ t, RunRow strict r sym f row v w t ∧ w.extendsHeap t := by
  rw [trial,Bool.and_eq_true] at ok
  obtain ⟨i,a,d,args,ref,all,captured,visible,expected⟩ := ready
  obtain ⟨log,u,array,_,wu⟩ := TemporalTypes.literal r w (vs := []) (by decide)
  obtain ⟨t,called⟩ := call strict (ctx.keep wu) (accepted ok.2)
  have wt := World.append wu called.kept
  exact ⟨t,⟨i,a,d,args,log,u,ref,all,captured,visible,bound _ _ _,bound _ _ _,bound _ _ _,
    array,bound _ _ _,called,expected.later wt⟩,wt⟩

open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

inductive Visits (strict : Bool) (r : Realm) (sym : SymbolId) (f : Family) (a n : Nat) :
    World S → Nat → List Row → List V → World S → Prop where
  | done {w : World S} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Visits strict r sym f a n w n [] [] w
  | next {w u t : World S} {pos : Nat} {row : Row} {ns : List Row} {v : V} {vs : List V} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → pos < n →
      Reads w.heap a (indexKey pos) v → RunRow strict r sym f row v w u →
      Visits strict r sym f a n u (pos+1) ns vs t →
      Visits strict r sym f a n w pos (row::ns) (v::vs) t

theorem visits (strict : Bool) (ctx : Context r sym f w) (ok : ns.all (trial f) = true)
    (ready : Staged w ns vs) (table : Available w a n i vs) :
    ∃ t, Visits strict r sym f a n w i ns vs t ∧ w.extendsHeap t := by
  induction ns generalizing w vs i with
  | nil =>
    cases ready
    have done : i = n := table.1
    rw [done]
    exact ⟨_,.done (table.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row ns ih =>
    cases ready with
    | @next _ v _ tail rowOK later =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨len,get⟩ := table.2 _ (World.unchanged _)
      obtain ⟨u,eval,wu⟩ := runRow strict ctx ok.1 rowOK
      obtain ⟨t,rest,ut⟩ := ih (ctx.keep wu) ok.2 (later.keep wu) (table.next wu)
      have lt : i < n := by
        have eq : i + (tail.length+1) = n := table.1
        rw [← eq,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.next len lt (get 0 v rfl) eval rest,World.append wu ut⟩

end JsProof.Test262.TemporalConstructorInfinity
