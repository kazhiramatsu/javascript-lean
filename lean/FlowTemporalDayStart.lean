import FlowTemporalDayTrace
import FlowTemporalDistanceProjection

/-!
A script reserves all constants before any initialization. Bind
the calendar, allocate the options object in the incoming realm and
initialize options. The source date cells stay uninitialized until
their own declarations are reached.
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

open TemporalDistanceComposition (bindings bindings_iff)
open TemporalMoveComposition (declarations constants_iff)
open TemporalDay (Started names Pending keys)

def start (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalDay.Program)
    (target : Object) (opt : ObjectId) (g : Env) : Plan S :=
  choose fun e => choose fun f =>
    before (fun _ _ => TemporalPlans.Trace (declarations strict .constant (names ctx))
      ⟨target,[]⟩ () e) <|
    before (fun _ _ => Initialize strict e (key "calendar") (str ctx.params.system.name) f) <|
    after (push (TemporalMerge.options r.base) opt)
      (fun _ _ => Initialize strict f (key "options") (.object opt) g ∧
        Pending g (keys ctx.statements))

theorem start_iff :
    Pass (start strict r ctx target opt g) w a t b ↔
    Started strict ctx target g opt ∧ opt = w.heap.nodes.length ∧
      t = w.push (TemporalMerge.options r.base) none ∧ b = a := by
  rw [start,choose_iff]
  constructor
  · rintro ⟨e,run⟩
    obtain ⟨f,run⟩ := choose_iff.mp run
    rw [before_iff,constants_iff,before_iff,initialize_iff,after_iff,push_iff,initialize_iff] at run
    obtain ⟨decl,cal,made,init,names⟩ := run
    exact ⟨⟨⟨e,f,decl,cal,init⟩,names⟩,made⟩
  · rintro ⟨⟨⟨e,f,decl,cal,init⟩,names⟩,made⟩
    exact ⟨e,choose_iff.mpr ⟨f,before_iff.mpr ⟨constants_iff.mpr decl,before_iff.mpr
      ⟨initialize_iff.mpr cal,after_iff.mpr ⟨push_iff.mpr made,initialize_iff.mpr init,names⟩⟩⟩⟩⟩

def scope (strict : Bool) (ctx : TemporalDay.Program) (target : Object) (opt : ObjectId) :
    Option Env := do
  let e ← bindings strict .constant ⟨target,[]⟩ (names ctx)
  let f ← e.initialize (key "calendar") (str ctx.params.system.name)
  f.initialize (key "options") (.object opt)

theorem scope_image (ok : Started strict ctx target g opt) :
    scope strict ctx target opt = some g := by
  obtain ⟨e,f,decl,cal,init⟩ := ok.lexical
  exact Assign.bind_some_iff.mpr ⟨e,bindings_iff.mp (constants_iff.mpr decl),
    Assign.bind_some_iff.mpr ⟨f,cal.init,init.init⟩⟩

theorem start_exact (strict : Bool) (global : Object) (live : TemporalMerge.Live r ctx.params w)
    (a : Calendars) (distinct : TemporalDay.unique (names ctx)) :
    let opt := w.heap.nodes.length
    let t := w.push (TemporalMerge.options r.base) none
    ∃ g, scope strict ctx global opt = some g ∧ Pass (start strict r ctx global opt g) w a t a ∧
      TemporalDay.State r ctx.params opt (fun _ => none) g t a ∧
      Pending g (keys ctx.statements) ∧ Extension w a t a ∧ g.target = global := by
  let opt := w.heap.nodes.length
  obtain ⟨_,node,slot,keep⟩ := w.push_state (TemporalMerge.options r.base) none
  obtain ⟨e,created,tdz,_,start⟩ :=
    TemporalDay.declare (.script strict) distinct (e := ⟨global,[]⟩) (fun _ _ => rfl)
  change Pending e (key "calendar" :: key "options" :: keys ctx.statements) at tdz
  obtain ⟨f,cal,tdz⟩ := tdz.start (.script strict) (str ctx.params.system.name)
  obtain ⟨g,options,tdz⟩ := tdz.start (.script strict) (.object opt)
  have begun : Started strict ctx global g opt := ⟨⟨e,f,created,cal,options⟩,tdz⟩
  exact ⟨g,scope_image begun,start_iff.mpr ⟨begun,rfl,rfl,rfl⟩,
    ⟨live.keep keep,options.keeps cal.now,options.now,⟨node,slot⟩,fun h => nomatch h⟩,tdz,
    TemporalDay.same keep a,options.target.trans (cal.target.trans start)⟩

end JsProof.Test262.TemporalDayComposition
