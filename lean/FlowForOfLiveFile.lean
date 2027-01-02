import FlowForOfLiveRun
import Test262ForOfLive

/-!
Compose creation, initial effects, every visit and final exhaustion.
The full resulting collection and cursor are available to a subsequent
client. Deletion with reinsertion is distinguishable from replacement
at the saved physical end of a live keyed table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfLiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Live (Atom Sample Collection Edit Changed Edited registered keyedKind)
variable {c d : Collection} {e : Edit} {es fs : List Edit}
open ForOf.Live (Scan Pull Body Goal Iterated)
variable {s t : World} {out : Scan} {x : Sample} {j n : Nat} {b : Body}
  {xs : List Sample} {p : Program}

open ForOf.Live (lex read check fresh History)
variable {strict : Bool} {source : String}

def scriptBody (p : Program) : Query.Op (List Sample × World) :=
  insist (fresh p.literal) <|
    (isolate p.literal (edit p.setup)).bind fun pair =>
      isolate (p.start pair.2) (run p.body p.count)

theorem history_iff :
    Trace (scriptBody p) () (xs,t) () ↔ fresh p.literal = true ∧ History p xs t := by
  rw [scriptBody]
  cases h : fresh p.literal with
  | false =>
    exact ⟨(fun tr => by cases trace_iff.mp tr),fun bad => nomatch bad.1⟩
  | true =>
    rw [and_iff_right rfl,insist,ite_eq_left rfl,bind_iff]
    constructor
    · rintro ⟨⟨⟨⟩,d⟩,⟨⟩,prep,ran⟩
      obtain ⟨hist,len⟩ := run_iff.mp (isolate_trace.mp ran).1
      exact ⟨d,edit_iff.mp (isolate_trace.mp prep).1,hist,len⟩
    · rintro ⟨d,prep,hist,len⟩
      exact ⟨((),d),(),isolate_trace.mpr ⟨edit_iff.mpr prep,rfl⟩,
        isolate_trace.mpr ⟨run_iff.mpr ⟨hist,len⟩,rfl⟩⟩

theorem check_iff :
    check p = true ↔ ∃ xs t, Trace (scriptBody p) () (xs,t) () := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨empty,ran⟩
    cases h : ForOf.Live.execute p with
    | none => rw [h] at ran;cases ran
    | some pair =>
      obtain ⟨xs,t⟩ := pair
      exact ⟨xs,t,history_iff.mpr ⟨empty,ForOf.Live.history_iff.mp h⟩⟩
  · rintro ⟨xs,t,tr⟩
    obtain ⟨empty,ran⟩ := history_iff.mp tr
    exact ⟨empty,by rw [ForOf.Live.history_iff.mpr ran];rfl⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p xs t, LexedWith lex strict source ts ∧ read ts = some p ∧
    Trace (scriptBody p) () (xs,t) ()

theorem pass_iff : Pass strict source ↔ ForOf.Live.Pass strict source :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl history_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨xs,t,tr⟩ := check_iff.mp ok
  exact ⟨ts,p,xs,t,lexedWith lex bind comment tokens strict,parsed,tr⟩

theorem replay (ok : Pass strict source) :
    ∃ ts p xs t, LexedWith lex strict source ts ∧ read ts = some p ∧
      check p = true ∧ ForOf.Live.execute p = some (xs,t) ∧ xs.length = p.count ∧
      t.count = p.count ∧ t.data.Valid ∧ t.data.kind = p.literal.kind ∧
      Trace next t .done t := by
  obtain ⟨ts,p,xs,t,lexed,read,chk,exe,len,count,valid,kind,last⟩ :=
    ForOf.Live.replay (pass_iff.mp ok)
  exact ⟨ts,p,xs,t,lexed,read,chk,exe,len,count,valid,kind,next_iff.mpr ⟨last,rfl⟩⟩

theorem reinsert {table : Objects.Keyed.Table} {paired k old}
    (valid : Objects.Keyed.Valid registered (keyedKind paired) table)
    (hit : Objects.Keyed.lookup k table = some old) (v : Atom) :
    let replaced := Collection.keyed paired (Objects.Keyed.write k v table)
    let readded := Collection.keyed paired (Objects.Keyed.write k v (Objects.Keyed.erase k table))
    Trace (pull table.length) replaced .done replaced ∧
    Trace (pull table.length) readded
      (.item (if paired then .pair k v else .one k) (table.length+1)) readded :=
  let contrast := ForOf.Live.existing_after_pause valid hit v
  ⟨pull_iff.mpr ⟨contrast.1,rfl⟩,pull_iff.mpr ⟨contrast.2,rfl⟩⟩

end JsProof.Test262.ForOfLiveComposition
