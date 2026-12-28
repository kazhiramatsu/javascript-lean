import Test262TemporalWrongSample

/-!
A two-element literal holds the sample and its printable description.
Read the live outer length on every step, including the final one.
All nested rows and their fresh symbols are created before iteration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
open TemporalCalendar (Wrap Open wrap)
open TemporalInfinity (Along)
variable {g : ObjectId} {n pos : Nat} {dynamic : Bool} {vs : List V}

structure Row where
  sample : Sample
  label : Text
  deriving Lean.ToExpr

inductive Evaluate (r : Realm) : World S → List Row → List V → World S → Prop where
  | empty {w : World S} : Evaluate r w [] [] w
  | cons {w u z t : World S} {row : Row} {rows : List Row} {v x : V} {xs : List V} :
      Make r w row.sample v u → Wrap r u v (some row.label) x z → Evaluate r z rows xs t →
      Evaluate r w (row::rows) (x::xs) t

def Pair (route : Route) (dynamic : Bool) (w : World S) (x : V) :=
  ∃ v label, Open w v (some label) x ∧ Stable route dynamic w v

def Valid (route : Route) (dynamic : Bool) (w : World S) (xs : List V) :=
  ∀ x, x ∈ xs → ∀ u, w.extendsHeap u → Pair route dynamic u x

variable {rows : List Row}

def ReadyRows (route : Route) (dynamic : Bool) (rows : List Row) :=
  ∀ row, row ∈ rows → accepts route dynamic row.sample = true

theorem evaluate (h : Library w r route.target i g) (ok : ReadyRows route dynamic rows) :
    ∃ xs z, Evaluate r w rows xs z ∧ xs.length = rows.length ∧ w.extendsHeap z ∧
      Valid route dynamic z xs := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ mem => by cases mem⟩
  | cons row rows ih =>
    obtain ⟨v,u,made,valid,wu⟩ := make h (ok row (.head _))
    obtain ⟨x,z,pair,view,uz⟩ := wrap r u v (some row.label)
    have wz := World.append wu uz
    obtain ⟨xs,y,tail,size,zy,good⟩ := ih (h.later wz) (fun c p => ok c (.tail _ p))
    refine ⟨_,_,.cons made pair tail,congrArg Nat.succ size,World.append wz zy,?_⟩
    intro c mem endState ext
    cases mem with
    | head =>
      have later := World.append zy ext
      exact ⟨v,row.label,view _ later,valid.later (World.append uz later)⟩
    | tail _ sub => exact good c sub endState ext

theorem walk {step : TemporalTypes.Action S} (h : Along step vs w)
    (avail : TemporalTypes.Available w i n pos vs) :
    ∃ z, TemporalTypes.Walk step i n w pos vs z ∧ w.extendsHeap z := by
  induction vs generalizing w pos with
  | nil =>
    have eq : pos = n := avail.1
    rw [eq]
    exact ⟨_,.done (avail.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    have lt : pos < n := by
      have eq : pos + (xs.length+1) = n := avail.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨len,read⟩ := avail.2 _ (World.unchanged _)
    obtain ⟨u,step,wu⟩ := h x (.head _) w (World.unchanged _)
    obtain ⟨z,rest,uz⟩ := ih (h.tail.later wu) (avail.next wu)
    exact ⟨_,.more len lt (read 0 x rfl) step rest,World.append wu uz⟩

end JsProof.Test262.TemporalWrong
