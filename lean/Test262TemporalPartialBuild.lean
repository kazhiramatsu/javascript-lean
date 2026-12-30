import Test262TemporalPartialRows

/-!
Build the row operands and any nested arrays first. Allocation
of later elements keeps each earlier value, internal slot and message
reachable. The outer array will contain these exact references.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}
open TemporalTypes (Available)
variable {s : Style} {row : Row} {rows : List Row} {y : V} {vs : List V} {a n k : Nat}

inductive Wrap (r : Realm) (s : Style) (w : World S) (x : V) (m : Option Text) :
    V → World S → Prop
  | direct : s ≠ .destructure → Wrap r s w x m x w
  | pair {a : Nat} {t : World S} : s = .destructure →
      TemporalTypes.Literal r w (rowValues x m) a t → Wrap r s w x m (.object a) t

def Contents (s : Style) (w : World S) (y x : V) (m : Option Text) :=
  if s = .destructure then
    ∃ a, y = .object a ∧ Available w a (rowValues x m).length 0 (rowValues x m)
  else y = x

theorem wrap (r : Realm) (s : Style) (w : World S) (x : V) (m : Option Text) :
    ∃ y t, Wrap r s w x m y t ∧ Contents s t y x m ∧ w.extendsHeap t := by
  by_cases h : s = .destructure
  · have small : (rowValues x m).length ≤ Arrays.maxLength := by
      cases m <;> simp only [rowValues,List.length_cons,List.length_nil] <;> decide
    obtain ⟨a,t,made,av,ext⟩ := TemporalTypes.literal r w small
    exact ⟨_,_,.pair h made,by rw [Contents,ite_eq_left h]; exact ⟨_,rfl,av⟩,ext⟩
  · exact ⟨x,w,.direct h,by rw [Contents,ite_eq_right h],World.unchanged _⟩

def Item (r : Realm) (f : Family) (s : Style) (w : World S) (row : Row) (y : V) :=
  ∃ x, Contents s w y x row.message ∧ Evidence r f w x ∧ Displayed r s x row.message

theorem Item.more (h : Item r f s w row y) (ext : w.extendsHeap t) : Item r f s t row y := by
  obtain ⟨x,content,ev,showed⟩ := h
  refine ⟨x,?_,ev.more ext,showed⟩
  unfold Contents at *
  split <;> rename_i h
  · rw [ite_eq_left h] at content
    obtain ⟨a,rfl,av⟩ := content
    exact ⟨_,rfl,av.later ext⟩
  · rw [ite_eq_right h] at content
    exact content

inductive Built (strict : Bool) (r : Realm) (i : ObjectId) (s : Style) :
    List Row → World S → List V → World S → Prop
  | done {w : World S} : Built strict r i s [] w [] w
  | more {w t u v : World S} {x y : V} {row : Row} {rows : List Row} {vs : List V} :
      Evaluate strict r i w row.arg x t → Wrap r s t x row.message y u →
      Built strict r i s rows u vs v → Built strict r i s (row::rows) w (y::vs) v

inductive Items (r : Realm) (f : Family) (s : Style) (w : World S) : List Row → List V → Prop
  | nil : Items r f s w [] []
  | cons {row : Row} {rows : List Row} {y : V} {vs : List V} :
      Item r f s w row y → Items r f s w rows vs → Items r f s w (row::rows) (y::vs)

theorem Items.more (items : Items r f s w rows vs) (ext : w.extendsHeap t) :
    Items r f s t rows vs := by
  induction items with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.more ext) ih

theorem build (strict : Bool) (live : Home r e f w) (obj : Ready r w f i)
    (ok : rows.all (good f s) = true) :
    ∃ vs t, Built strict r i s rows w vs t ∧ Items r f s t rows vs ∧
      vs.length = rows.length ∧ w.extendsHeap t := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.done,.nil,rfl,World.unchanged _⟩
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨x,t,did,wt,ev,msg⟩ := prepare strict live obj ok.1
    obtain ⟨y,u,made,got,tu⟩ := wrap r s t x row.message
    have item : Item r f s u row y := ⟨x,got,ev.more tu,msg⟩
    have wu := World.append wt tu
    obtain ⟨vs,v,built,items,len,uv⟩ := ih (live.more wu) (obj.preserved wu) ok.2
    exact ⟨_,_,.more did made built,.cons (item.more uv) items,congrArg Nat.succ len,
      World.append wu uv⟩

end JsProof.Test262.TemporalPartial
