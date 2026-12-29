import Test262TemporalObservedCheck

/-!
Construction order and fresh object identities in the Script realm.
The expected array is a dense literal. The observed array is represented
by the log in unfoldReads. The proxy handle is distinct from the
target, and the original target data remain available after the call.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalOptions (fieldKey)
variable {S : Type} {r : Realm} {w t : World S} {p : Program} {a d i : ObjectId}

variable {b : Bag} {labels : List Objects.Value}

structure Handles (b : Bag) (labels : List Objects.Value) (w : World S) (a d i : ObjectId) : Prop where
  expected : TemporalTypes.Available w a labels.length 0 labels
  target : w.heap.node d = some (table b)
  proxy : w.heap.node i = some {}
  distinct : d ≠ i

theorem Handles.later (h : Handles b labels w a d i) (e : w.extendsHeap t) : Handles b labels t a d i :=
  ⟨h.expected.later e,(e.2 _ _ h.target).1,(e.2 _ _ h.proxy).1,h.distinct⟩

theorem Handles.reflect {k : Field} {v : Entry} (h : Handles b labels w a d i)
    (found : fetch k b = some v) (call : Calls S) :
    Objects.get call w.heap d (fieldKey k) (.object i) 1 = some (.normal v.value,w.heap) := by
  rw [Objects.get,search,h.target]
  dsimp only
  rw [own found]
  rfl

def Installed (r : Realm) (b : Bag) (labels : List Objects.Value) (w : World S) (a d i : ObjectId) (t : World S) :=
  ∃ u v, TemporalTypes.Literal r w labels a u ∧
    d = u.heap.nodes.length ∧ v = u.push (table b) none ∧
    i = v.heap.nodes.length ∧ t = v.push {} none

theorem install (r : Realm) (w : World S) (b : Bag) (size : labels.length ≤ Arrays.maxLength) :
    ∃ a d i t, Installed r b labels w a d i t ∧ Handles b labels t a d i ∧ w.extendsHeap t := by
  obtain ⟨a,u,array,expected,wu⟩ := TemporalTypes.literal r w size
  let v := u.push (table b) none
  obtain ⟨_,target,_,uv⟩ := World.push_state u (table b) none
  obtain ⟨fresh,proxy,_,vt⟩ := World.push_state v {} none
  have diff : u.heap.nodes.length ≠ v.heap.nodes.length := Nat.ne_of_lt (Heap.node_lt target)
  have pres := World.append uv vt
  exact ⟨a,_,_,_,⟨u,v,array,rfl,rfl,rfl,rfl⟩,
    ⟨expected.later pres,(vt.2 _ _ target).1,proxy,diff⟩,World.append wu pres⟩

structure Operands (r : Realm) (p : Program) (w : World S) (x y : ObjectId) : Prop where
  receiver : Ready r w p.site.family x
  argument : p.kind = .difference → Ready r w p.site.family y

inductive Made (r : Realm) (p : Program) (w : World S) : ObjectId → ObjectId → World S → Prop where
  | one {t : World S} : TemporalInvalid.New r w p.first.input x t → p.other = none → Made r p w x x t
  | two {t : World S} {entry : Fixture} : TemporalInvalid.New r w p.first.input x u →
      p.other = some entry → TemporalInvalid.New r u entry.input y t → Made r p w x y t

theorem make (r : Realm) (w : World S) (ok : Checked p) :
    ∃ x y t, Made r p w x y t ∧ Operands r p t x y ∧ w.extendsHeap t := by
  obtain ⟨x,u,first,ready,wu⟩ := TemporalInvalid.new_value r w ok.input
  have aux := ok.other
  unfold Program.auxiliary at aux
  split at aux
  · cases eq : p.other with
    | none => rw [eq] at aux; cases aux
    | some entry =>
      rw [eq] at aux
      obtain ⟨y,t,second,branded,ut⟩ :=
        TemporalInvalid.new_value r u (x := entry.input) (f := p.site.family) aux
      exact ⟨x,y,t,.two first eq second,⟨ready.preserved ut,fun _ => branded⟩,World.append wu ut⟩
  · exact ⟨x,x,u,.one first (Option.isNone_iff_eq_none.mp aux),
      ⟨ready,fun _ => ready⟩,wu⟩

end JsProof.Test262.TemporalObserved
