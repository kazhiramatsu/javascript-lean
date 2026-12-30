import Test262TemporalConstructorInfinityClosures

/-!
Build the entire nested literal before iterating. The outer array retains the references to each distinct row, argument list and expected array throughout all later allocations.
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

theorem createRow (r : Realm) (w : World S) (ok : trial f row = true) :
    ∃ v t, Created r row w v t ∧ Visible t row v ∧ w.extendsHeap t := by
  rw [trial,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨xs,u,prep,nodes,size,wu⟩ := closures w row.factories
  obtain ⟨a,y,args,all,uy⟩ := TemporalTypes.literal r u (vs := xs) (by rw [size]; exact ok.1.1)
  obtain ⟨d,z,log,labels,yz⟩ := TemporalTypes.literal r y (vs := wanted row)
    (by rw [wanted,List.length_map]; exact ok.1.2)
  obtain ⟨i,t,triple,ready,zt⟩ := TemporalTypes.literal r z (vs := cells row a d)
    (by change 3 ≤ Arrays.maxLength; decide)
  have yt := World.append yz zt
  have ut := World.append uy yt
  exact ⟨_,t,⟨xs,u,a,y,d,z,i,prep,args,log,triple,rfl⟩,
    ⟨i,a,d,xs,rfl,ready,nodes.keep ut,all.later yt,labels.later zt⟩,World.append wu ut⟩

inductive Rows (r : Realm) : World S → List Row → List V → World S → Prop where
  | done {w : World S} : Rows r w [] [] w
  | next {w u t : World S} {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Created r row w v u → Rows r u ns vs t → Rows r w (row::ns) (v::vs) t

inductive Staged (w : World S) : List Row → List V → Prop where
  | done : Staged w [] []
  | next {row : Row} {v : V} {ns : List Row} {vs : List V} :
      Visible w row v → Staged w ns vs → Staged w (row::ns) (v::vs)

theorem Staged.keep (h : Staged w ns vs) (ex : w.extendsHeap t) : Staged t ns vs := by
  induction h with
  | done => exact .done
  | next ready _ ih => exact .next (ready.keep ex) ih

theorem createTable (r : Realm) (w : World S) (ok : ns.all (trial f) = true) :
    ∃ vs t, Rows r w ns vs t ∧ Staged t ns vs ∧ vs.length = ns.length ∧ w.extendsHeap t := by
  induction ns generalizing w with
  | nil => exact ⟨[],w,.done,.done,rfl,World.unchanged _⟩
  | cons row ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,u,created,ready,wu⟩ := createRow r w ok.1
    obtain ⟨vs,t,rest,tail,size,ut⟩ := ih u ok.2
    exact ⟨v::vs,t,.next created rest,.next (ready.keep ut) tail,
      congrArg Nat.succ size,World.append wu ut⟩

end JsProof.Test262.TemporalConstructorInfinity
