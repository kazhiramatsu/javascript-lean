import FlowTemporalFutureCompare
import FlowTemporalInvalidThrow
import FlowTemporalTablesChoice

/-!
Compose resolution, argument construction, receiver entry, conversion
failure and the error assertion. The suffix runs in the exact world
left by its predecessor, including the caught error object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : TemporalFuture.Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


open TemporalInvalidComposition (catchRange catch_iff)

def invoke (strict : Bool) (global : Object) (env : CalendarId.Host) (r : Realm)
    (p : TemporalFuture.Program) (i : ObjectId) (x : Text) (trial : Trial) : Code S Unit :=
  seq (resolve strict global r p i) <|
    (arguments r x trial.input).bind fun args =>
      seq (entry r p i trial args) <|
        seq (reject env p.family p.op x args trial.input) (catchRange r)

theorem invoke_iff : Runs sys (invoke strict global env r p i x trial) w () t ↔
    Call strict env r p i x trial w t := by
  rw [invoke,seq_iff]
  constructor
  · rintro ⟨_,look,rest⟩
    obtain ⟨got,rfl⟩ := resolve_iff.mp look
    obtain ⟨args,u,built,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨v,entered,tail⟩ := seq_iff.mp next
    obtain ⟨_,failed,done⟩ := seq_iff.mp tail
    obtain ⟨bad,rfl⟩ := reject_iff.mp failed
    exact ⟨got,args,u,v,arguments_iff.mp built,entry_iff.mp entered,bad,catch_iff.mp done⟩
  · rintro ⟨got,args,u,v,built,entered,bad,done⟩
    exact ⟨_,resolve_iff.mpr ⟨got,rfl⟩,Runs.bind (arguments_iff.mpr built)
      (seq_iff.mpr ⟨_,entry_iff.mpr entered,seq_iff.mpr
        ⟨_,reject_iff.mpr ⟨bad,rfl⟩,catch_iff.mpr done⟩⟩)⟩

def count (trial : Trial) := bags trial.input + (if trial.first then 0 else 1) + 1

theorem invoke_growth (h : Call strict env r p i x trial w t) : Growth w t (count trial) 0 := by
  obtain ⟨_,_,_,_,arg,entered,_,caught⟩ := h
  exact add (add (arguments_growth arg) (entry_growth entered)) (exception caught)

def series (strict : Bool) (global : Object) (env : CalendarId.Host) (r : Realm)
    (p : TemporalFuture.Program) (i : ObjectId) (x : Text) (trials : List Trial) : Code S Unit :=
  Flow.Series.compile (invoke strict global env r p i x) trials

theorem series_iff : Runs sys (series strict global env r p i x trials) w () t ↔
    TemporalInfinity.Sequence (Call strict env r p i x) trials w t :=
  TemporalTables.sequence_iff invoke_iff

theorem series_append {ys : List Trial} :
    Trace (series strict global env r p i x (trials ++ ys)) w () t ↔
      ∃ mid, Trace (series strict global env r p i x trials) w () mid ∧
        Trace (series strict global env r p i x ys) mid () t :=
  Flow.Series.trace_append

end JsProof.Test262.TemporalFutureComposition
