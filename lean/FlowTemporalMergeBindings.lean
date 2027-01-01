import FlowTemporalMergeSeries

/-!
The two lexical cells are reserved before options initialization.
Read the options binding and check that the receiver is still in the
temporal dead zone. Only a successful factory call initializes it.
Both constants reject every subsequent attempted assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMergeComposition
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
open TemporalMerge (Trial Ready)
variable {ctx : TemporalMerge.Program} {x : Trial} {xs ys : List Trial}
  {name : String}

open Flow.Counter (edit edit_iff)

def reserve (strict : Bool) (name : String) (opt : ObjectId) : Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (edit fun s => s.declare (.script strict) (key "options") .constant) <|
  Flow.Counter.seq (edit fun s => s.declare (.script strict) (key name) .constant) <|
    edit fun s => s.initialize (key "options") (.object opt)

theorem reserve_iff :
    Flow.Counter.Trace (reserve strict name opt) ⟨target,[]⟩ () e ↔
    ∃ f g, (TopLevel.Env.mk target []).declare (.script strict) (key "options") .constant = some f ∧
      f.declare (.script strict) (key name) .constant = some g ∧
      g.initialize (key "options") (.object opt) = some e := by
  rw [reserve,Flow.Counter.seq_iff]
  constructor
  · rintro ⟨f,first,rest⟩
    obtain ⟨g,second,init⟩ := Flow.Counter.seq_iff.mp rest
    rw [edit_iff] at first second init
    exact ⟨f,g,first,second,init⟩
  · rintro ⟨f,g,first,second,init⟩
    refine ⟨f,?_,Flow.Counter.seq_iff.mpr ⟨g,?_,?_⟩⟩
    all_goals rw [edit_iff]; assumption

def Start (strict : Bool) (target : Object) (name : String) (opt : ObjectId) (e : Env) :=
  Flow.Counter.Trace (reserve strict name opt) ⟨target,[]⟩ () e ∧
  Flow.Counter.Trace (Flow.Counter.see strict (key "options") (.object opt)) e () e ∧
  e.read (.script strict) (key name) = none

def Finish (strict : Bool) (target : Object) (name : String) (opt id : ObjectId) (e f : Env) :=
  Flow.Counter.Trace (edit fun s => s.initialize (key name) (.object id)) e () f ∧
  Flow.Counter.Trace (Flow.Counter.see strict (key "options") (.object opt)) f () f ∧
  Flow.Counter.Trace (Flow.Counter.see strict (key name) (.object id)) f () f ∧
  f.target = target ∧
  ∀ v, f.assign (.script strict) (key "options") v = none ∧
    f.assign (.script strict) (key name) v = none

theorem bindings_iff :
    (∃ e f, Start strict target name opt e ∧ Finish strict target name opt id e f) ↔
      TemporalMerge.Bindings strict target name opt id := by
  constructor
  · rintro ⟨e,f,⟨enter,policy,tdz⟩,init,again,read,same,noset⟩
    obtain ⟨u,v,first,second,put⟩ := reserve_iff.mp enter
    exact ⟨u,v,e,f,first,second,put,(Flow.Counter.see_iff.mp policy).1,tdz,edit_iff.mp init,
      (Flow.Counter.see_iff.mp again).1,(Flow.Counter.see_iff.mp read).1,same,noset⟩
  · rintro ⟨u,v,e,f,first,second,put,policy,tdz,init,again,read,same,noset⟩
    exact ⟨e,f,⟨reserve_iff.mpr ⟨u,v,first,second,put⟩,Flow.Counter.see_iff.mpr ⟨policy,rfl⟩,tdz⟩,
      edit_iff.mpr init,Flow.Counter.see_iff.mpr ⟨again,rfl⟩,
      Flow.Counter.see_iff.mpr ⟨read,rfl⟩,same,noset⟩

def scope (strict : Bool) (target : Object) (name : String) (opt id : ObjectId) :
    Option Env := do
  let u ← (TopLevel.Env.mk target []).declare (.script strict) (key "options") .constant
  let v ← u.declare (.script strict) (key name) .constant
  let e ← v.initialize (key "options") (.object opt)
  e.initialize (key name) (.object id)

theorem scope_image (first : Start strict target name opt e)
    (last : Finish strict target name opt id e f) :
    scope strict target name opt id = some f := by
  obtain ⟨u,v,one,two,init⟩ := reserve_iff.mp first.1
  rw [scope,one]
  dsimp only [Bind.bind,Option.bind]
  rw [two]
  dsimp only [Option.bind]
  rw [init]
  exact edit_iff.mp last.1

end JsProof.Test262.TemporalMergeComposition
