import FlowTemporalChainHistory

/-!
Assign the actual enumerated pair, look up the factory and inspect
each field of its argument. Construct a single immutable starting
date, then thread all subsequent dates through the change sequence.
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

open TemporalMerge (origin)
open TemporalChain (Bag Row)

def Reads (p : Params) (fields : Fields) (ref : ObjectId) (w : World S) :=
  ∀ k : TemporalTypes.Part, TemporalWorld.Trace
    (TemporalWorld.checkAt 2 ref k.key (TemporalTypes.readValue (origin p fields k))) w () w

theorem reads_iff :
    Reads p fields ref w ↔ ∀ k, TemporalTypes.Seen w ref k (origin p fields k) :=
  ⟨fun h k => (TemporalWorld.checkAt_iff.mp (TemporalWorld.trace_iff.mp (h k))).1,
    fun h k => TemporalWorld.trace_iff.mpr (TemporalWorld.checkAt_iff.mpr ⟨h k,rfl⟩)⟩

def row (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (xs : List Assertion)
    (name : String) (ref : ObjectId) (fields : Fields) (e g : Env) : Plan S :=
  before (fun w _ => Bag r p fields ref w) <|
    choose fun f =>
    before (fun _ _ => AssignPair strict e name ref f) <|
    resolve strict r.root r.factory p.factory <|
    before (fun w _ => Reads p fields ref w) <|
    choose fun i => choose fun v =>
    TemporalWith.resolveDate p (fields.prepare p.system.eras p.kind) v <|
    before (fun _ _ => (v.read p.system p.kind).era.isSome = true) <|
      seq (install r.prototype p v i) <|
        before (fun t b => At r p v t b i) <|
        before (fun _ _ => InCal strict f i) <|
          steps strict r p v i xs i v f g

theorem row_iff :
    Pass (row strict r p xs name ref fields e g) w a t b ↔
      Row strict r p xs name ref fields e w a g t b := by
  rw [row,before_iff,choose_iff]
  constructor
  · rintro ⟨bag,f,run⟩
    rw [before_iff,assign_iff,resolve_iff,before_iff,reads_iff,choose_iff] at run
    obtain ⟨assigned,lookup,args,i,more⟩ := run
    obtain ⟨v,last⟩ := choose_iff.mp more
    rw [TemporalWith.resolveDate_iff,before_iff,seq_iff] at last
    obtain ⟨chosen,era,u,l,create,body⟩ := last
    obtain ⟨made,new,rfl⟩ := install_iff.mp create
    rw [before_iff,before_iff,inCal_iff,steps_iff] at body
    exact ⟨bag,lookup,args,f,i,v,u,assigned,chosen,era,made,new,body⟩
  · rintro ⟨bag,lookup,args,⟨f,i,v,u,assigned,chosen,era,made,new,atI,bind,run⟩⟩
    exact ⟨bag,f,before_iff.mpr ⟨assign_iff.mpr assigned,resolve_iff.mpr ⟨lookup,
      before_iff.mpr ⟨reads_iff.mpr args,choose_iff.mpr ⟨i,choose_iff.mpr
      ⟨v,TemporalWith.resolveDate_iff.mpr ⟨chosen,before_iff.mpr ⟨era,seq_iff.mpr
      ⟨u,_,install_iff.mpr ⟨made,new,rfl⟩,before_iff.mpr
        ⟨atI,before_iff.mpr ⟨inCal_iff.mpr bind,steps_iff.mpr run⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def rowImage (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (xs : List Assertion)
    (name : String) (ref : ObjectId) (fields : Fields)
    (e : Env) (w : World S) (a : Calendars) : Option (Env × World S × Calendars) := do
  let f ← assignPair strict e name ref
  let v ← (fields.prepare p.system.eras p.kind).propose p.system p.kind
  let (i,u,l) ← TemporalWith.create r p v w a
  let (_,_,g,t,b) ← journey strict r p xs i v f u l
  return (g,t,b)

theorem row_image (ok : Pass (row strict r p xs name ref fields e g) w a t b) :
    rowImage strict r p xs name ref fields e w a = some (g,t,b) := by
  obtain ⟨f,i,v,u,assigned,chosen,_,made,_,_,_,run⟩ := (row_iff.mp ok).construct
  obtain ⟨j,z,done⟩ := steps_image (steps_iff.mpr run)
  exact Assign.bind_some_iff.mpr ⟨_,assign_image (assign_iff.mpr assigned),
    Assign.bind_some_iff.mpr ⟨_,TemporalWith.proposed chosen,Assign.bind_some_iff.mpr
      ⟨(i,u,_),Assign.bind_some_iff.mpr ⟨_,made,rfl⟩,Assign.bind_some_iff.mpr ⟨_,done,rfl⟩⟩⟩⟩

end JsProof.Test262.TemporalChainComposition
