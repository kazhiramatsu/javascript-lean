import FlowTemporalCalendarInputValues

/-!
A spread reads the same indexed array twice. Only the first invocation
appends an explicit undefined. Constructor conversion uses the matching
literal sequence and returns the actual payload and new identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInputComposition
open Objects Objects.Temporal TemporalCalendarInput
open TemporalInvalid (Realm Ready text)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalCalendar (Cell Row Sample)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalFuture (calendarIndex literals)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalCalendarInput.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x y : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
  {a : Intrinsics} {q : Route} {l d : List Literal} {arg : V} {fault : Fault}
open TemporalTextComposition (pick pick_iff)
open TemporalFutureComposition (resolve resolve_iff gate gate_iff Enters getter getter_iff)


def spread (j : ObjectId) (l : List Literal) : Code S Unit :=
  TemporalFutureComposition.walk (fun _ => .done ()) j (literals l).length 0 (literals l)

theorem spread_iff : Runs sys (spread j l) w () t ↔ Spread w j l ∧ w = t := by
  have each : ∀ _ ∈ literals l, ∀ {w t : World S}, Runs sys (.done ()) w () t ↔ w = t :=
    fun _ _ => ⟨fun step => by cases step;rfl,fun eq => by cases eq;exact .done⟩
  unfold spread
  rw [TemporalFutureComposition.walk_iff (step:=fun _ u t => u = t) each]
  constructor
  · intro h
    cases unchanged h
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h

def applySpread (strict : Bool) (global : Object) (r : Realm) (a : Intrinsics) (f : Family)
    (l : List Literal) (i array : ObjectId) (args : List V) (d : List Literal) :
    Code S (Payload × ObjectId) :=
  let q := Route.ctor f l []
  seq (spread array l) <|
  seq (dispatch strict global r q i args) <|
    (pick (TemporalAccessorComposition.construct ⟨f,d⟩)).bind fun v =>
      (make r a q v).bind fun dest => .done (v,dest)

theorem apply_iff : Runs sys (applySpread strict global r a f l i k args d) w (v,j) t ↔
    Spread w k l ∧ Dispatch strict r (.ctor f l []) i args w ∧
    Input.Valid ⟨f,d⟩ v ∧ TemporalCalendarInput.Result r a (.ctor f l []) w v j t := by
  unfold applySpread
  rw [seq_iff]
  constructor
  · rintro ⟨_,items,next⟩
    obtain ⟨all,rfl⟩ := spread_iff.mp items
    obtain ⟨_,seen,tail⟩ := seq_iff.mp next
    obtain ⟨called,rfl⟩ := dispatch_iff.mp seen
    obtain ⟨_,_,computed,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨ok,rfl⟩ := pick_iff.mp computed
    obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp last
    cases done
    exact ⟨all,called,TemporalAccessorComposition.construct_iff.mp ok,make_iff.mp made⟩
  · rintro ⟨items,called,ok,made⟩
    exact ⟨w,spread_iff.mpr ⟨items,rfl⟩,seq_iff.mpr ⟨w,dispatch_iff.mpr ⟨called,rfl⟩,
      Runs.bind (pick_iff.mpr ⟨TemporalAccessorComposition.construct_iff.mpr ok,rfl⟩)
        (Runs.bind (make_iff.mpr made) .done)⟩⟩

end JsProof.Test262.TemporalCalendarInputComposition
