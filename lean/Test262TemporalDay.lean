import Test262TemporalDayRun

/-!
Start from a live realm and instantiate a fresh Script environment.
Both modes execute the same declarations and checked calls on the same
heap. A concrete realm witnesses the required intrinsic properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)

def names (p : Program) := key "calendar" :: key "options" :: keys p.statements

def check (p : Program) :=
  unique (names p) && run p.params (fun _ => none) p.statements

structure Started (strict : Bool) (p : Program) (global : Object) (a : Env) (opt : ObjectId) : Prop where
  lexical : ∃ e f,
    Declare (.script strict) ⟨global,[]⟩ (names p) e ∧
    Initialized (.script strict) e (key "calendar") (str p.params.system.name) f ∧
    Initialized (.script strict) f (key "options") (.object opt) a
  pending : Pending a (keys p.statements)

structure Verified (strict : Bool) (p : Program) : Prop where
  factory : p.params.factory.Listed
  method : p.params.site.target.Listed
  possible : Live TemporalMerge.Example.realm p.params (TemporalMerge.Example.world p.params)
  execute : ∀ (S : Type) (w : World S) (store : Calendars) (r : Host) (global : Object),
    Live r p.params w →
    let opt := w.heap.nodes.length
    let t := w.push (TemporalMerge.options r.base) none
    ∃ a f u later d, Started strict p global a opt ∧
      Executes strict r p.params opt a t store p.statements f u later ∧
      Extension w store u later ∧ State r p.params opt d f u later ∧ f.target = global

theorem verified {p : Program} (ok : check p) (strict : Bool) : Verified strict p := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known p.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known p.params.kind).2,TemporalMerge.Example.live p.params,?_⟩
  intro S w store r global live
  obtain ⟨distinct,runOK⟩ := Bool.and_eq_true_iff.mp ok
  let opt := w.heap.nodes.length
  let t := w.push (TemporalMerge.options r.base) none
  obtain ⟨_,node,slot,keep⟩ := w.push_state (TemporalMerge.options r.base) none
  obtain ⟨e,created,tdz,_,start⟩ :=
    declare (.script strict) distinct (e := ⟨global,[]⟩) (fun _ _ => rfl)
  change Pending e (key "calendar" :: key "options" :: keys p.statements) at tdz
  obtain ⟨f,cal,tdz⟩ := tdz.start (.script strict) (str p.params.system.name)
  obtain ⟨a,options,tdz⟩ := tdz.start (.script strict) (.object opt)
  have ready : State r p.params opt (fun _ => none) a t store :=
    ⟨live.keep keep,options.keeps cal.now,options.now,⟨node,slot⟩,fun h => nomatch h⟩
  obtain ⟨z,u,later,d,steps,ex,post,last⟩ := execute strict ready tdz runOK
  exact ⟨a,z,u,later,d,⟨⟨e,f,created,cal,options⟩,tdz⟩,steps,(same keep store).trans ex,post,
    last.trans (options.target.trans (cal.target.trans start))⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalDay
