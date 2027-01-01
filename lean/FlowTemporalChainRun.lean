import FlowTemporalChainSetup

/-!
The default plan has exactly the old endpoint relation. The
canonical variant fixes the hidden metadata during enumeration. Its
traces can also be used wherever the default plan is expected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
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
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open TemporalChain (Vars names scope)
open TemporalDay (Extension)
variable {exactSlots : Bool}

def rows (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (id : ObjectId) (extra : Option ObjectId) (e g : Env) : Plan S :=
  choose fun f =>
    seq (row strict r ctx.params ctx.changes "year2000" id ctx.first e f)
      (remaining strict r ctx.params ctx.changes f ctx.other extra g)

theorem rows_iff :
    Pass (rows strict r ctx id extra e g) w a t b ↔
    ∃ f m l, TemporalChain.Row strict r ctx.params ctx.changes "year2000" id ctx.first e w a f m l ∧
      TemporalChain.Remaining strict r ctx.params ctx.changes f m l ctx.other extra g t b := by
  rw [rows,choose_iff]
  exact exists_congr fun _ => seq_iff.trans (exists_congr fun _ => exists_congr fun _ =>
    and_congr row_iff remaining_iff)

def run (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (g : Env) (exactSlots : Bool := false) : Plan S :=
  capture fun w a =>
    choose fun i => choose fun id => choose fun extra => choose fun e =>
      after (seq (setup strict r ctx i id extra e exactSlots)
        (rows strict r ctx id extra e g))
        fun t b => Vars (names ctx.changes) g ∧ g.locals = (scope ctx.params i).locals ∧
          Extension w a t b

def Executed (strict : Bool) (r : TemporalMerge.Realm) (ctx : TemporalChain.Program)
    (w : World S) (a : Calendars) (g : Env) (t : World S) (b : Calendars) :=
  ∃ i id extra u e f m l, TemporalChain.Input r ctx w i id extra u ∧
    TemporalChain.Initialize strict ctx.params i (scope ctx.params i) ∧
    TemporalChain.Declare strict (scope ctx.params i) (names ctx.changes) e ∧
    e.read (.script strict) (key "cases") = some (.object i) ∧
    e.read (.script strict) (key "calendar") = some (str ctx.params.system.name) ∧
    TemporalChain.Row strict r ctx.params ctx.changes "year2000" id ctx.first e u a f m l ∧
    TemporalChain.Remaining strict r ctx.params ctx.changes f m l ctx.other extra g t b ∧
    Vars (names ctx.changes) g ∧ g.locals = (scope ctx.params i).locals ∧ Extension w a t b

theorem split_run :
    Pass (run strict r ctx g exactSlots) w a t b ↔
    ∃ i id extra e u,
      Pass (input r ctx i id extra exactSlots) w a u a ∧ Header strict ctx i e ∧
      Pass (rows strict r ctx id extra e g) u a t b ∧
      Vars (names ctx.changes) g ∧ g.locals = (scope ctx.params i).locals ∧ Extension w a t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨i,run⟩
    obtain ⟨id,run⟩ := choose_iff.mp run
    obtain ⟨h,run⟩ := choose_iff.mp run
    obtain ⟨e,run⟩ := choose_iff.mp run
    obtain ⟨both,post⟩ := after_iff.mp run
    obtain ⟨u,l,start,more⟩ := seq_iff.mp both
    obtain ⟨first,header⟩ := setup_iff.mp start
    have same : l = a := by
      cases exactSlots
      · exact (input_iff.mp first).2
      · exact (input_iff.mp (input_image first).2).2
    subst l
    exact ⟨i,id,h,e,u,first,header,more,post⟩
  · rintro ⟨i,id,h,e,u,first,header,more,post⟩
    exact ⟨i,choose_iff.mpr ⟨id,choose_iff.mpr ⟨h,choose_iff.mpr ⟨e,after_iff.mpr
      ⟨seq_iff.mpr ⟨u,a,setup_iff.mpr ⟨first,header⟩,more⟩,post⟩⟩⟩⟩⟩

theorem execution_iff :
    Pass (run strict r ctx g) w a t b ↔ Executed strict r ctx w a g t b := by
  rw [split_run]
  constructor
  · rintro ⟨i,id,h,e,u,first,header,more,post⟩
    obtain ⟨init,decl,casesRead,calendar⟩ := header_iff.mp header
    obtain ⟨f,m,l,rowOne,rowTwo⟩ := rows_iff.mp more
    exact ⟨i,id,h,u,e,f,m,l,(input_iff.mp first).1,init,decl,casesRead,calendar,rowOne,rowTwo,post⟩
  · rintro ⟨i,id,h,u,e,f,m,l,first,init,decl,casesRead,calendar,rowOne,rowTwo,post⟩
    exact ⟨i,id,h,e,u,input_iff.mpr ⟨first,rfl⟩,header_iff.mpr ⟨init,decl,casesRead,calendar⟩,
      rows_iff.mpr ⟨f,m,l,rowOne,rowTwo⟩,post⟩

theorem accepted (ran : Pass (run strict r ctx g true) w a t b) :
    Pass (run strict r ctx g) w a t b := by
  obtain ⟨i,id,h,e,u,first,header,more,post⟩ := split_run.mp ran
  exact split_run.mpr ⟨i,id,h,e,u,(input_image first).2,header,more,post⟩

end JsProof.Test262.TemporalChainComposition
