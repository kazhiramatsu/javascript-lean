import Test262TemporalCalendarInputLoop

/-!
The second call reads a mutable lexical binding after its assignment.
In the for-of loop the source array contains the actual strings. Every
iteration constructs a distinct object and reads the inherited getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

def Reassigned (strict : Bool) (x y : Text) :=
  ∀ env : TopLevel.Env, ∃ init a b : TopLevel.Env,
    init.read (.script strict) (key "arg") = none ∧
    init.initialize (key "arg") (text x) = some a ∧
    a.read (.script strict) (key "arg") = some (text x) ∧
    a.assign (.script strict) (key "arg") (text y) = some b ∧
    b.read (.script strict) (key "arg") = some (text y) ∧
    b.target = env.target ∧ ∀ k, key "arg" ≠ k →
      b.read (.script strict) k = env.read (.script strict) k

theorem reassigned (strict : Bool) (x y : Text) : Reassigned strict x y := by
  intro env
  let init := env.push (key "arg") ⟨none,true⟩
  let a := init.push (key "arg") ⟨some (text x),true⟩
  let b := a.push (key "arg") ⟨some (text y),true⟩
  refine ⟨init,a,b,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _,TopLevel.assign_head _ _ _ _ _,TopLevel.read_head _ _ _ _,rfl,?_⟩
  intro k ne
  simp only [b,a,init,TopLevel.read_other _ _ ne]

def validText (m : Bool) : V → Bool
  | .primitive (.text s) => usesISO m s
  | _ => false

def Visit (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (z : V) (w t : World S) :=
  ∃ x, z = text x ∧ Success strict env r a q i x w t

theorem visit (strict : Bool) (env : CalendarId.Host) (h : Context r a q i w) (z : V)
    (ok : validText q.method z = true) :
    ∃ t, Visit strict env r a q i z w t ∧ w.extendsHeap t := by
  cases z with
  | primitive d =>
    cases d with
    | text s =>
      obtain ⟨_,done,ext⟩ := success strict env h (x := s) ok
      exact ⟨_,⟨_,rfl,done⟩,ext⟩
    | _ => cases ok
  | _ => cases ok

def Results (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (q : Route)
    (i : ObjectId) (xs : List Text) (w t : World S) :=
  ∃ j u, TemporalTypes.Literal r w (xs.map text) j u ∧
    TemporalTypes.Walk (Visit strict env r a q i) j xs.length u 0 (xs.map text) t

theorem results (strict : Bool) (env : CalendarId.Host) (h : Context r a q i w) {xs : List Text}
    (ok : legal q (.values xs) = true) :
    ∃ t, Results strict env r a q i xs w t ∧ w.extendsHeap t := by
  rw [legal,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have small : (xs.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact ok.1.2
  obtain ⟨j,u,arr,avail,wu⟩ := TemporalTypes.literal r w small
  rw [List.length_map] at avail
  have all : (xs.map text).all (validText q.method) = true := by
    rw [List.all_map]; exact ok.2
  obtain ⟨t,walk,ut⟩ := TemporalTypes.walk (Visit strict env r a q i) (validText q.method) avail
    (fun z _ e => visit strict env (h.more (World.append wu e)) z) all
  exact ⟨_,⟨_,_,arr,walk⟩,World.append wu ut⟩

end JsProof.Test262.TemporalCalendarInput
