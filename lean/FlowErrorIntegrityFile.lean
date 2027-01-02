import FlowErrorIntegrityRun

/-!
Recover the checked program and the strictly stronger-looking
all-ordinary-objects clause from one concrete VM run. The universal
clause then follows from the ordinary integrity walk for any heap
whose receiver has unique keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorIntegrityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorFamily (World errorObject)
open Objects (Heap ObjectId)
open Objects.Integrity (Level ordinary Task)
open ErrorIntegrity (initial)
variable {S : Type} {h t : Heap S} {i : ObjectId} {b : Bool} {level : Level}
  {p : ErrorIntegrity.Program}

open ErrorIntegrity (lexAll parse check observe)

def Verified (q : ErrorIntegrity.Program) :=
  ∃ final, Trace (run q) initial q.expected final

theorem accepted (proof : ErrorIntegrity.Verified p) : check p = true := by
  obtain ⟨⟨i,s,made,_,_,_,t,set,test⟩,_⟩ := proof
  rw [check,decide_eq_true_eq,observe,made]
  dsimp only [Bind.bind,Option.bind]
  rw [set]
  dsimp only [Bind.bind,Option.bind]
  rw [test]
  rfl

theorem exactly : Verified p ↔ p.expected = true := by
  constructor
  · rintro ⟨_,path⟩
    obtain ⟨_,valid⟩ := canonical p
    exact (unique path valid).1
  · intro yes; rw [Verified,yes]; exact canonical p

theorem verified_iff : Verified p ↔ ErrorIntegrity.Verified p := by
  constructor
  · intro proof
    have yes := exactly.mp proof
    have made := ErrorIntegrity.constructed p.family p.message
    have facts := ErrorFamily.built initial p.family.proto p.message
    cases eq : initial.build p.family.proto p.message with
    | mk value s =>
      rw [eq] at facts made
      obtain ⟨j,rfl,fresh,seen,role,_⟩ := facts
      rw [ErrorIntegrity.Verified,yes]
      exact ⟨⟨j,s,made,fresh,seen,role,
          checked_iff.mp (any_slots seen (ErrorIntegrity.unique_keys ..))⟩,
        fun slot keys => checked_iff.mp (any_slots slot keys)⟩
  · rintro ⟨⟨_,_,made,_,_,_,ok⟩,_⟩
    exact checked_run made (checked_iff.mpr ok)

theorem check_iff : check p = true ↔ Verified p :=
  ⟨fun h => verified_iff.mpr (ErrorIntegrity.verified h),fun h => accepted (verified_iff.mp h)⟩

theorem all_objects (ok : Verified p) {o : Objects.Object}
    (present : h.node i = some o) (keys : o.Unique) : Checked h i p.level p.expected :=
  checked_iff.mpr ((verified_iff.mp ok).2 present keys)

def Pass (strict : Bool) (src : String) :=
  ∃ ts q, LexedWith lexAll strict src ts ∧ parse ts = some q ∧ Verified q

theorem pass_iff {strict src} : Pass strict src ↔ ErrorIntegrity.Pass strict src := by
  constructor
  · rintro ⟨_,_,input,parsed,path⟩; exact ⟨_,_,input,parsed,verified_iff.mp path⟩
  · rintro ⟨_,_,input,parsed,ran⟩; exact ⟨_,_,input,parsed,verified_iff.mpr ran⟩

theorem pass {src header body : String} {ts : Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lexed : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lexed strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (proof : Pass strict src) :
    ∃ ts q, LexedWith lexAll strict src ts ∧ parse ts = some q ∧ check q = true := by
  obtain ⟨_,_,lexed,read,path⟩ := proof
  exact ⟨_,_,lexed,read,check_iff.mpr path⟩

end JsProof.Test262.ErrorIntegrityComposition
