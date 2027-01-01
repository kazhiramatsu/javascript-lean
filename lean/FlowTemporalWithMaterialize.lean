import FlowTemporalWithReturn

/-!
Build the source-field bag and, when supplied, inspect the options.
The date is created with its own symbol-free calendar map update.
These primitives are shared by declarations and calls to Temporal.from.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

variable {src : TemporalMerge.Source} {rest : Plan S}

def option (r : TemporalMerge.Realm) (opt : ObjectId) (reject : Bool) (rest : Plan S) : Plan S :=
  if reject then policy r opt rest else before (fun w _ => OptionAt r.base w opt) rest

theorem option_iff :
    Pass (option r opt reject rest) w a t b ↔ OptionAt r.base w opt ∧ Pass rest w a t b := by
  cases reject
  · exact before_iff
  · exact policy_iff

def newDate (r : TemporalMerge.Realm) (p : Params) (fields : Fields)
    (opt i : ObjectId) (v : DateValue) : Plan S :=
  choose fun j =>
    seq (prepare r.base (TemporalMerge.origin p fields) j) <|
      policy r opt <| resolveDate p (fields.prepare p.system.eras p.kind) v <|
        install r.prototype p v i

theorem newDate_iff :
    Pass (newDate r p fields opt i v) w a t b ↔
      (∃ j u, TemporalMerge.Prepared r.base w (TemporalMerge.origin p fields) j u ∧
        OptionAt r.base u opt ∧ u.create r.prototype (v.payload p.kind) = some (i,t) ∧
        World.Created u r.prototype (v.payload p.kind) i t) ∧
      Resolved (fields.prepare p.system.eras p.kind) p.system p.kind v ∧
      b = put a i p.system := by
  rw [newDate,choose_iff]
  constructor
  · rintro ⟨j,run⟩
    obtain ⟨u,l,make,last⟩ := seq_iff.mp run
    obtain ⟨bag,rfl⟩ := prepare_iff.mp make
    rw [policy_iff,resolveDate_iff,install_iff] at last
    obtain ⟨options,built,create,new,eq⟩ := last
    exact ⟨⟨j,u,bag,options,create,new⟩,built,eq⟩
  · rintro ⟨⟨j,u,bag,options,create,new⟩,built,eq⟩
    exact ⟨j,seq_iff.mpr ⟨u,a,prepare_iff.mpr ⟨bag,rfl⟩,
      policy_iff.mpr ⟨options,resolveDate_iff.mpr ⟨built,install_iff.mpr ⟨create,new,eq⟩⟩⟩⟩⟩

def bagWorld (r : TemporalMerge.Realm) (fields : TemporalMerge.Source) (w : World S) :=
  w.push (TemporalTypes.build r.base (TemporalMerge.bag fields)) none

def create (r : TemporalMerge.Realm) (p : Params) (v : DateValue) (w : World S) (a : Calendars) :
    Option (ObjectId × World S × Calendars) := do
  let (i,t) ← w.create r.prototype (v.payload p.kind)
  return (i,t,put a i p.system)

def fromFields (r : TemporalMerge.Realm) (p : Params) (fields : Fields) (w : World S) (a : Calendars) :
    Option (ObjectId × DateValue × World S × Calendars) := do
  let u := bagWorld r (TemporalMerge.origin p fields) w
  let v ← (fields.prepare p.system.eras p.kind).propose p.system p.kind
  let (i,t,b) ← create r p v u a
  return (i,v,t,b)

theorem from_image (ok : Pass (newDate r p fields opt i v) w a t b) :
    fromFields r p fields w a = some (i,v,t,b) := by
  obtain ⟨⟨j,u,bag,_,invoke,_⟩,built,rfl⟩ := newDate_iff.mp ok
  have fresh := bag.made.2.2
  subst u
  exact Assign.bind_some_iff.mpr ⟨_,proposed built,Assign.bind_some_iff.mpr
    ⟨(_,t,_),Assign.bind_some_iff.mpr ⟨_,invoke,rfl⟩,rfl⟩⟩

end JsProof.Test262.TemporalWith
