import FlowTemporalFutureExecute

/-!
The fixed future-calendar inventory has one final world across all
calendar hosts. The profile's existing realm and initialization conditions
remain in force. No production rule fixes the host extensions.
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


def File (strict : Bool) (p : TemporalFuture.Program) : Prop :=
  Checked p ∧ ∀ {S : Type} (r : Realm) (w : World S), Live r p w →
    ∃ t, Growth w t (allocations p) 0 ∧
      ∀ global env, Trace (compile strict global env r p) w () t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,run⟩
    refine ⟨ok,?_⟩
    intro S env r w live
    obtain ⟨t,_,all⟩ := run r w live
    exact ⟨t,(execution_iff ok live).mp (all {} env)⟩
  · rintro ⟨ok,run⟩
    refine ⟨ok,?_⟩
    intro S r w live
    obtain ⟨t,actual⟩ := run S CalendarId.minimal r w live
    exact ⟨t,post actual,fun _ _ => (execution_iff ok live).mpr (executed_host actual)⟩

theorem realized (h : File strict p) :
    ∃ r, ∃ w t : World Unit, Live r p w ∧ Growth w t (allocations p) 0 ∧
      ∀ global env, Trace (compile strict global env r p) w () t := by
  obtain ⟨t,ok⟩ := h.2 _ _ (Example.live p)
  exact ⟨_,_,t,Example.live p,ok⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalFuture.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TemporalFuture.pass raw comment tokens parsed ok strict)

end JsProof.Test262.TemporalFutureComposition
