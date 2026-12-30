import Test262TemporalConstructorInfinityWalk

/-!
Execute the direct assertions, build the observer table and traverse every row in the same realm. The number of dimensioned cases is bounded by ten for this fragment. The conversion and stopping theorems hold for arbitrary argument lists.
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

inductive Begin (strict : Bool) (r : Realm) (sym : SymbolId) (f : Family) :
    World S → List Direct → World S → Prop where
  | done {w : World S} : Begin strict r sym f w [] w
  | next {w u t : World S} {entry : Direct} {ds : List Direct} :
      entry.family = f → Call strict r sym f false entry.args [] w u →
      Begin strict r sym f u ds t → Begin strict r sym f w (entry::ds) t

theorem beginCalls {ds : List Direct} (strict : Bool) (ctx : Context r sym f w)
    (ok : ds.all (initial f) = true) :
    ∃ t, Begin strict r sym f w ds t ∧ w.extendsHeap t := by
  induction ds generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true,initial,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨u,run⟩ := call strict ctx (accepted ok.1.2)
    obtain ⟨t,later,ut⟩ := ih (ctx.keep run.kept) ok.2
    exact ⟨_,.next ok.1.1 run later,World.append run.kept ut⟩

def Executed (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (w t : World S) :=
  ∃ u vs y i z, Begin strict r sym p.target w p.first u ∧ Rows r u p.rows vs y ∧
    TemporalTypes.Literal r y vs i z ∧ Bound strict "tests" (.object i) ∧
    Staged z p.rows vs ∧ Visits strict r sym p.target i vs.length z 0 p.rows vs t ∧
    Staged t p.rows vs ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  (target p.target).Listed ∧ 0 < p.first.length ∧ 0 < p.rows.length ∧
    ∀ (S : Type) r sym (w : World S), Context r sym p.target w → ∃ t, Executed strict r sym p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨admit,ds,ns,hi⟩,front⟩,all⟩ := ok
  refine ⟨TemporalBuiltin.listed admit,ds,ns,?_⟩
  intro S r sym w ctx
  obtain ⟨u,first,wu⟩ := beginCalls strict ctx front
  obtain ⟨vs,y,created,ready,same,uy⟩ := createTable r u all
  have small : vs.length ≤ Arrays.maxLength := by
    rw [same]; exact Nat.le_trans hi (by decide)
  obtain ⟨i,z,arr,entries,yz⟩ := TemporalTypes.literal r y small
  have wz := World.append wu (World.append uy yz)
  have staged := ready.keep yz
  obtain ⟨t,loop,zt⟩ := visits strict (ctx.keep wz) all staged entries
  exact ⟨t,u,vs,y,i,z,first,created,arr,bound _ _ _,staged,loop,
    staged.keep zt,World.append wz zt⟩

theorem realized (h : Verified strict p) :
    ∃ r sym, ∃ w t : World Unit, Context r sym p.target w ∧ Executed strict r sym p w t := by
  obtain ⟨r,sym,w,ctx⟩ := example_ctx p.target
  obtain ⟨t,exec⟩ := h.2.2.2 _ _ _ _ ctx
  exact ⟨r,sym,w,t,ctx,exec⟩

end JsProof.Test262.TemporalConstructorInfinity
