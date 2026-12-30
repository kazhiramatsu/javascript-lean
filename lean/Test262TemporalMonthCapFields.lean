import Test262TemporalMonthCapArray

/-!
A missing tuple field is justified by the array's length, and
requires a default binder. Record patterns read actual own properties.
Later allocations preserve both kinds of evidence.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (LiteralObject OptionsObject CaughtTrace literal option allocateError)
open TemporalMonthReference (Instance host)
open TemporalLunarDelta (Preserves exposed factory)

variable {s : Civil.System} {xs : List Period} {k : Kind} {a : Entry} {q : Query}
variable {S : Type} {r : Realm} {w u t : World S} {i j n : Nat}
variable {h h' : Heap S} {vs : List Objects.Value} {v : Objects.Value} {rs : List Entry}

inductive Form where
  | simple | pair (fallback : Bool) | record

def form : Kind → Form
  | .pairs b => .pair b
  | .western _ | .lunar | .leap _ => .record
  | _ => .simple

def Visible (r : Realm) (h : Heap S) (k : Kind) (a : Entry) (v : Objects.Value) :=
  match form k with
  | .simple => v = codeValue a
  | .pair _ => ∃ j, v = Objects.Value.object j ∧ Dense h j 0 (tuple a)
  | .record => ∃ j, v = Objects.Value.object j ∧
      h.node j = some (TemporalMonthBound.bag r (rowFields k a))

theorem Visible.keep (vis : Visible r h k a v) (keep : Preserves h h') : Visible r h' k a v := by
  unfold Visible at *
  cases hform : form k <;> rw [hform] at vis
  · exact vis
  · obtain ⟨j,eq,d⟩ := vis
    exact ⟨j,eq,d.keep keep⟩
  · obtain ⟨j,eq,node⟩ := vis
    exact ⟨j,eq,keep _ _ node⟩

def Loaded (h : Heap S) (k : Kind) (a : Entry) (v : Objects.Value) :=
  match form k with
  | .simple => v = codeValue a
  | .record => ∃ j, v = Objects.Value.object j ∧ allRead h j (rowFields k a)
  | .pair fallback => ∃ j, v = Objects.Value.object j ∧ TagOrder.Read h j 0 (codeValue a) ∧
      match a.reference with
      | some y => TagOrder.Read h j 1 (numeric y) ∧ firstYear a = y
      | none => Dense h j 1 [] ∧ fallback = true ∧ firstYear a = 1972

theorem required {fallback : Bool} (pair : form k = .pair fallback)
    (ok : k.admits a) (miss : a.reference = none) : fallback = true := by
  cases k <;> cases pair
  cases fallback
  · rw [Kind.admits,miss] at ok
    cases ok
  · rfl

theorem loaded (ok : Derived s xs k a) (vis : Visible r h k a v) : Loaded h k a v := by
  unfold Visible at vis
  unfold Loaded
  cases hform : form k <;> rw [hform] at vis
  · exact vis
  · obtain ⟨j,eq,d⟩ := vis
    obtain ⟨one,second⟩ := Dense.next d
    refine ⟨j,eq,one,?_⟩
    cases y : a.reference with
    | some x =>
      rw [y] at second
      exact ⟨(Dense.next second).1,by rw [firstYear,y]; rfl⟩
    | none =>
      rw [y] at second
      exact ⟨second,required hform ok.accepts y,by rw [firstYear,y]; rfl⟩
  · obtain ⟨j,eq,node⟩ := vis
    exact ⟨j,eq,TemporalLunarDelta.readAll (r:=host r) node ok.binding⟩

end JsProof.Test262.TemporalMonthCap
