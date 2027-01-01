import FlowTemporalDayRun

/-!
Relate both the original chunked reader and the direct lexer to
the same instruction plans. The reference heap is a live instance.
The universal theorem also allows arbitrary prior calendar entries and
global objects. The arithmetic checker supplies a representative run,
without assuming any execution in the existing script semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

open TemporalMerge (Live)
open TemporalMerge.Example (world realm)
open TemporalDay.Fragments (assemble read Snapshot)

structure File (strict : Bool) (ctx : TemporalDay.Program) : Prop where
  factory : ctx.params.factory.Listed
  method : ctx.params.site.target.Listed
  possible : Live realm ctx.params (world ctx.params)
  execute : ∀ (S : Type) (w : World S) (a : Calendars) (r : TemporalMerge.Realm) (target : Object),
    Live r ctx.params w → ∃ f t b, TemporalDense.Pass (run strict r ctx target f) w a t b

theorem file_iff :
    File strict ctx ↔ TemporalDay.Verified strict ctx := by
  constructor
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S w a r target live
    obtain ⟨f,t,b,ran⟩ := h.execute S w a r target live
    obtain ⟨e,d,executed⟩ := execution_iff.mp ran
    exact ⟨e,f,t,b,d,executed⟩
  · intro h
    refine ⟨h.factory,h.method,h.possible,?_⟩
    intro S w a r target live
    obtain ⟨e,f,t,b,d,executed⟩ := h.execute S w a r target live
    exact ⟨f,t,b,execution_iff.mpr ⟨e,d,executed⟩⟩

theorem constructed (strict : Bool) (ok : TemporalDay.check ctx) : File strict ctx := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known ctx.params.kind).1,
    TemporalBuiltin.listed (TemporalMerge.known ctx.params.kind).2,TemporalMerge.Example.live _,?_⟩
  intro S w a r target live
  obtain ⟨_,f,t,b,_,ran,_⟩ := canonical_result strict ok live target a
  exact ⟨f,t,b,ran⟩

theorem concrete (file : File strict ctx) :
    ∃ f t b, TemporalDense.Pass (run strict realm ctx {} f) (world ctx.params) (fun _ => none) t b :=
  file.execute _ _ _ _ _ file.possible

def Direct (mode : Bool) (effective : String) :=
  ∃ ts p, LexedWith TemporalDay.lexAll mode effective ts ∧ TemporalDay.parse ts = some p ∧ File mode p

theorem direct_iff {effective : String} :
    Direct strict effective ↔ TemporalDay.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

def Pass (mode : Bool) (effective : String) :=
  ∃ header body k items p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (read k) true items body ∧ assemble k items = some p ∧ File mode p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalDay.Fragments.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (ok : TemporalDay.check snap.program = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨header,body,_,_,_,congrArg (script strict) bind,comment,snap.tree.source,snap.parse,
    constructed strict ok⟩

end JsProof.Test262.TemporalDayComposition
