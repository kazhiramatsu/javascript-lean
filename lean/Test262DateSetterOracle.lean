import Test262DateSetterRead

/-!
Expected values can allocate a fresh date and call its getTime. The
receiver from the preceding mutation must survive those allocations.
Only explicit assignment to date changes the identity under test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateSetter
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Read)
open DateStatic (Ready Called)
open DateRealm (Holds)
variable {S : Type} {r : Table} {fn i : ObjectId} {w : World S} {e out : Epoch}

def Expected.check (out e : Epoch) : Expected → Bool
  | .literals a b => decide (out = a ∧ e = b)
  | .staticTime p => decide (Dates.Input.eval (.fields p) = some out ∧ out = e)
  | .instance b => decide (b.eval = some out ∧ out = e)

inductive Computed (r : Table) (fn : ObjectId) (w : World S) :
    Expected → Epoch → Epoch → World S → Prop where
  | literals : Computed r fn w (.literals a b) a b w
  | staticTime : Called r fn w p v → Computed r fn w (.staticTime p) v v w
  | instance {j} : New r fn w b j v t → Read r t j .getTime v v →
      Computed r fn w (.instance b) v v t

theorem computed (pre : Ready r fn w) {x}
    (ok : Expected.check out e x = true) :
    ∃ t, Computed r fn w x out e t ∧ w.extendsHeap t := by
  cases x with
  | literals a b =>
    rw [Expected.check,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨w,.literals,World.refl _⟩
  | staticTime p =>
    rw [Expected.check,decide_eq_true_eq] at ok
    obtain ⟨build,rfl⟩ := ok
    exact ⟨w,.staticTime (DateStatic.called pre build),World.refl _⟩
  | «instance» b =>
    rw [Expected.check,decide_eq_true_eq] at ok
    obtain ⟨build,rfl⟩ := ok
    obtain ⟨j,t,created,post⟩ := fresh pre build
    exact ⟨t,.instance created (DateTable.time post.table created.allocate.holds),
      created.allocate.extendsOld⟩

def reset (e : Epoch) : Option Birth → Option Epoch
  | none => some e
  | some b => b.eval

inductive Rebound (r : Table) (fn : ObjectId) (w : World S) (i : ObjectId)
    (prior : Epoch) : Option Birth → World S → ObjectId → Epoch → Prop where
  | retained : Rebound r fn w i prior none w i prior
  | replaced {j} : New r fn w b j v t → Rebound r fn w i prior (some b) t j v

theorem rebound (pre : Ready r fn w) (obj : Holds r.realm w i e) {b v}
    (ok : reset e b = some v) :
    ∃ t j, Rebound r fn w i e b t j v ∧ Ready r fn t ∧ Holds r.realm t j v := by
  cases b with
  | none => cases ok; exact ⟨_,_,.retained,pre,obj⟩
  | some b =>
    obtain ⟨j,t,created,post⟩ := fresh pre (b := b) ok
    exact ⟨t,j,.replaced created,post,created.allocate.holds⟩

end JsProof.Test262.DateSetter
