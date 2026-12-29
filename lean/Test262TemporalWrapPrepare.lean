import Test262TemporalWrapScope

/-!
The Script declares and initializes its bindings once. Each subsequent
block allocates all its local names before creating any dates. The
largestUnit binding is fresh even after all local initializers have run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalMove (Executes cal policy)
open TemporalDay (Declare found declare)
open TemporalBoundary (declareOther)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}


def Prelude (strict opt : Bool) (r : Host) (c : Context) (target : Object) (w : World S)
    (a : Calendars) (f : Env) (t : World S) (b : Calendars) :=
  ∃ e, Declare (.script strict) ⟨target,[]⟩ (names (header opt)) e ∧
    Executes strict r.prior c e w a (header opt) f t b

theorem prepare (strict opt : Bool) (live : Ready r c.p w) (target : Object) (a : Calendars) :
    ∃ f t b, Prelude strict opt r c target w a f t b ∧ Extension w a t b ∧
      State r.prior c (initial opt) f t b ∧ Outer f := by
  have different : TemporalDay.unique (names (header opt)) := by cases opt <;> decide
  obtain ⟨e,bind,wait,_,_⟩ := declare (.script strict) different
    (e := ⟨target,[]⟩) (fun _ _ => rfl)
  have sc : Scope {} e (header opt) := by
    refine ⟨wait,?_⟩
    rintro (bad|bad)
    · cases bad
    · cases opt <;> contradiction
  have fresh : State r.prior c {} e w a := ⟨live.live.before,by intro _ _ h;cases h⟩
  obtain ⟨f,t,b,steps,ex,post⟩ := TemporalMove.execute strict fresh sc (start c opt)
  refine ⟨f,t,b,⟨e,bind,steps⟩,ex,post,?_⟩
  intro k kn ko
  have absent : k ∉ names (header opt) := by
    cases opt <;> simp only [header,Bool.false_eq_true,↓reduceIte,names,List.mem_cons,
      List.not_mem_nil,kn,ko,or_self,not_false_eq_true]
  have clean : (header opt).all TemporalMatrix.allowed := by cases opt <;> rfl
  exact (retained steps clean absent).trans (declareOther bind absent)

def Declared (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S)
    (a : Calendars) (q : Block) (f : Env) (t : World S) (b : Calendars) :=
  ∃ g, Declare (.script strict) e (names q.locals) g ∧
    Executes strict r.prior c g w a q.locals f t b

theorem enter (strict : Bool) (s : State r.prior c (initial opt) e w a) (root : Outer e)
    (ok : okNames q) (work : TemporalMove.run c (initial opt) q.locals = some st) :
    ∃ f t b, Declared strict r c e w a q f t b ∧ Extension w a t b ∧
      State r.prior c st f t b ∧ found f unitKey = none := by
  obtain ⟨fresh,apart⟩ := blockNames ok
  have empty : TemporalDay.vacant e (names q.locals) := by
    intro k hk
    obtain ⟨cn,co,_⟩ := apart k hk
    exact root k cn co
  obtain ⟨g,decl,wait,keep,_⟩ := declare (.script strict) fresh empty
  have sc : Scope (initial opt) g q.locals := by
    refine ⟨wait,?_⟩
    rintro (bad|bad)
    · cases opt <;> cases bad
    · rw [Block.locals,localNoHoist] at bad;contradiction
  have beginState : State r.prior c (initial opt) g w a := s.locals rfl (fun h => keep _ _ h)
  obtain ⟨f,t,b,steps,ex,post⟩ := TemporalMove.execute strict beginState sc work
  have notIn : unitKey ∉ names q.locals := fun h => (apart _ h).2.2 rfl
  refine ⟨f,t,b,⟨g,decl,steps⟩,ex,post,?_⟩
  exact (retained steps (locals q.dates) notIn).trans
    ((declareOther decl notIn).trans (root unitKey (by decide) (by decide)))

end JsProof.Test262.TemporalWrap
