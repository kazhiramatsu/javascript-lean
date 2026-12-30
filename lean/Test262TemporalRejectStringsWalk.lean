import Test262TemporalRejectStringsSyntax

/-!
The for-of iterator re-reads length even on its final next call.
ForEach uses the initially captured length. Every visited index is
an own string data property. Exceptions do not mutate the input array.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectStrings
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)

variable {S : Type} {r : Realm} {p : Program} {w : World S}
  {i a n : Nat} {xs : List Row}

def Bound (w : World S) (a length : Nat) :=
  Reads w.heap a lengthKey (.primitive (.number (.ofNat length)))

def LengthAt (p : Program) (a : Nat) (w : World S) :=
  p.callback = false → Bound w a p.rows.length

inductive Walk (strict : Bool) (r : Realm) (p : Program) (i a : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {start j} : LengthAt p a start → j = p.rows.length →
      Walk strict r p i a start j [] start
  | step {start mid out j arg rest} :
      LengthAt p a start → j < p.rows.length →
      Reads start.heap a (indexKey j) (TemporalInvalid.text arg) →
      Calls strict r p.site i arg start p.attempts mid →
      Walk strict r p i a mid (j+1) rest out →
      Walk strict r p i a start j (.single arg::rest) out

theorem visit (strict : Bool) (live : Live r p.site w) (shared : Shared r w p.site p.binding i)
    (admitted : p.attempts.all (Attempt.admitted p.site p.binding) = true)
    (stable : ∀ u, w.extendsHeap u → Bound u a p.rows.length ∧ Loaded u a n xs)
    (count : n + xs.length = p.rows.length)
    (ok : xs.all (plain p.site.family) = true) :
    ∃ t, Walk strict r p i a w n xs t ∧ w.extendsHeap t := by
  have base := stable _ (World.unchanged _)
  induction xs generalizing w n with
  | nil => exact ⟨_,.done (fun _ => base.1) count,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases x with
    | pair | triple => exact False.elim (Bool.false_ne_true ok.1)
    | single arg =>
      obtain ⟨u,one,kept⟩ := calls strict live shared (x := arg) ok.1 admitted
      have later : ∀ v, u.extendsHeap v → Bound v a p.rows.length ∧ Loaded v a (n+1) xs := by
        intro v more
        obtain ⟨fixed,loaded⟩ := stable v (World.append kept more)
        cases loaded with
        | cons _ _ tail => exact ⟨fixed,tail⟩
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at count
      obtain ⟨t,rest,pres⟩ := ih (live.preserved kept) (shared.preserved kept) later count ok.2
        (later _ (World.unchanged _))
      have lt := Nat.lt_of_succ_le (Nat.le.intro count)
      cases base.2 with
      | cons hit value _ =>
        cases value
        exact ⟨_,.step (fun _ => base.1) lt hit one rest,World.append kept pres⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) :=
  ∃ i a u t, TemporalInvalid.Initialize r w p.toProgram i a u ∧
    Bound u a p.rows.length ∧ Walk strict r p i a u 0 p.rows t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) : Prop :=
  p.site.target.Listed ∧ allowed p.site = true ∧ p.rows.isEmpty = false ∧
    p.attempts.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → Executed strict p r w

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨allow,listed⟩,binding⟩,bound⟩,nonempty⟩,called⟩,admitted⟩,rows⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,allow,nonempty,called,?_⟩
  intro T r start live
  obtain ⟨i,a,u,init,shared,dense,pres⟩ :=
    TemporalInvalid.initializeWorld (p := p.toProgram) r start binding bound
  obtain ⟨t,run,kept⟩ := visit (p := p) (a := a) (n := 0) strict (live.preserved pres)
    shared admitted dense (Nat.zero_add _) rows
  exact ⟨i,a,u,t,init,(dense u (World.unchanged u)).1,run,World.append pres kept⟩

end JsProof.Test262.TemporalRejectStrings
