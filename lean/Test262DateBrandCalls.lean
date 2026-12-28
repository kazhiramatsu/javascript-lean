import Test262DateBrandPrepare

/-!
Call-site effects precede the internal slot check. Keep all object and
exception allocations across later assertions, including repeated reads
of the same arguments object. Test262 checks the thrown constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateBrand
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Realm Live Loaded Caught)
variable {r : Realm} {m : Method} {w t : World Nat} {v : V} {args : List V}

inductive Evaluated (r : Realm) (w : World Nat) (v : V) :
    Receiver → V → World Nat → Prop where
  | scalar : Evaluated r w v (.scalar d) (.primitive d) w
  | saved : Evaluated r w v .saved v w
  | plain : Evaluated r w v .plain (.object w.heap.nodes.length)
      (w.push {prototype := some r.objectProto} none)
  | array : Arrays.literal (some r.arrayProto) [] = some o →
      Evaluated r w v .array (.object w.heap.nodes.length) (w.push o none)

theorem evaluated (r : Realm) (x : Receiver) (pre : Bare w v) :
    ∃ self t, Evaluated r w v x self t ∧ w.extendsHeap t ∧ t.slot self = none := by
  cases x with
  | scalar _ => exact ⟨_,_,.scalar,World.refl _,rfl⟩
  | saved => exact ⟨_,_,.saved,World.refl _,pre.empty⟩
  | plain =>
    obtain ⟨_,node,slot,pres⟩ := World.pushed w {prototype := some r.objectProto} none
    exact ⟨_,_,.plain,pres,(Bare.plain node slot).empty⟩
  | array =>
    let o := Arrays.build (some r.arrayProto) 0 []
    obtain ⟨_,node,slot,pres⟩ := World.pushed w o none
    exact ⟨_,_,.array (o := o) rfl,pres,(Bare.plain node slot).empty⟩

def Rejected (w : World Nat) (self : V) (args : List V) : Prop :=
  ∀ (A : Type) (k : Body Nat A), enter w self args k = some (.typeError,w)

theorem skips_counting {self} (early : Rejected w self args) :
    enter w self args (fun _ _ _ u => some (counting u)) = some (.typeError,w) :=
  early _ _

inductive Attempts (r : Realm) (m : Method) (v : V) (args : List V) :
    World Nat → List Receiver → World Nat → Prop where
  | nil {a} : Attempts r m v args a [] a
  | next {a b c d x xs self} :
      Loaded r a → Evaluated r a v x self b → Available r m.setter b args →
      Rejected b self args → Caught r b c →
      Attempts r m v args c xs d → Attempts r m v args a (x::xs) d

theorem attempts (xs : List Receiver) (pre : Live r m w) (ref : Bare w v)
    (ready : Available r m.setter w args) :
    ∃ t, Attempts r m v args w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨w,.nil,World.refl _⟩
  | cons x xs ih =>
    obtain ⟨self,b,eval,first,missing⟩ := evaluated r x ref
    obtain ⟨c,caught,more⟩ := DateRealm.caught (pre.preserved first)
    have step := World.append first more
    obtain ⟨d,rest,final⟩ := ih (pre.preserved step) (ref.keep step) (ready.keep step)
    exact ⟨d,.next pre.loaded eval (ready.keep first) (fun _ => (rejected_iff args).mpr missing)
      caught rest,World.append step final⟩

end JsProof.Test262.DateBrand
