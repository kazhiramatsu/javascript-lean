import FlowTemporalCalendarInputExecute

/-!
The lexical and parsing witnesses are unchanged. The VM starts in an
arbitrary environment. For every supported host and live temporal realm
the final world is exactly determined, including caught-error allocations
and the fresh-symbol supply. The separate example uses the sample realm.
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
open TopLevel (Env)
variable {e b : Env} {scriptBody : Script}
open TemporalFutureComposition (Growth add creation exception array_growth tuple_growth
  walk_growth literal_growth rowObjects rowSymbols setup_growth)


def File (strict : Bool) (p : TemporalCalendarInput.Program) :=
  Checked p ∧ ∀ {S : Type} (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (w : World S) (e : Env), Live r a p.route w →
      ∃ t, Executes strict env r a p e w (after e p.script) t ∧
        Growth w t (allocations p) (symbols p.script)

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    intro S env r a w live
    obtain ⟨t,run,_⟩ := all env r a w ⟨{},[]⟩ live
    exact ⟨t,((execution_iff ok live).mp run).2⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    intro S env r a w e live
    obtain ⟨t,performed⟩ := all S env r a w live
    exact ⟨t,(execution_iff ok live).mpr ⟨rfl,performed⟩,post performed⟩

def Realized (strict : Bool) (env : CalendarId.Host) (p : TemporalCalendarInput.Program)
    (t : World Unit) :=
  let e : Env := ⟨{},[]⟩
  Executes strict env Example.realm Example.extra p e (Example.world p.route) (after e p.script) t

theorem realized (ok : File strict p) (env : CalendarId.Host) :
    ∃ t, Realized strict env p t := by
  obtain ⟨t,run,_⟩ := ok.2 env _ _ _ ⟨{},[]⟩ (Example.live p.route)
  exact ⟨t,run⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p ∧
    ∀ env : CalendarId.Host, ∃ t, Realized strict env p t

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalCalendarInput.Certified strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,file,witness⟩
    refine ⟨ts,p,lex,read,file_iff.mp file,?_⟩
    intro env
    obtain ⟨t,run⟩ := witness env
    exact ⟨t,((execution_iff file.1 (Example.live _)).mp run).2⟩
  · rintro ⟨ts,p,lex,read,file,_⟩
    have good := file_iff.mpr file
    exact ⟨ts,p,lex,read,good,realized good⟩

theorem prove {src header body : String} {ts : Tokens}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  certified_iff.mpr (TemporalCalendarInput.prove raw comment tokens parsed ok strict)

end JsProof.Test262.TemporalCalendarInputComposition
