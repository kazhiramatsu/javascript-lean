import FlowTemporalStringPrecisionSeries

/-!
Resolve the constructor, convert its actual literals, create the branded
receiver and initialize its constant. The VM reports the intermediate
allocation state, so inversion recovers even that witness, for arbitrary
input worlds. No run is guessed by the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

open TemporalWorld (path path_step binding binding_iff)
open TemporalAccessorComposition (construct construct_iff)

def beginCall (strict : Bool) (r : Realm) (p : TemporalStringPrecision.Program) :
    Code S (Payload × ObjectId) :=
  seq (path strict {} r.root r.ctor (.ctor p.input.family.name)) <|
    match construct p.input with
    | none => .blocked "unsupported Temporal constructor arguments"
    | some v => (TemporalFields.create r.prototype v).bind fun i =>
      seq (binding strict {} p.receiver i) (.done (v,i))

theorem begin_iff :
    Flow.Runs sys (beginCall strict r p) w (v,i) u ↔
      p.input.Valid v ∧
      TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.input.family.name) ∧
      w.create r.prototype v = some (i,u) ∧ w.Created r.prototype v i u ∧
      TemporalBuiltin.Bound strict p.receiver i := by
  rw [beginCall,path_step]
  constructor
  · rintro ⟨read,start⟩
    cases trial : construct p.input with
    | none => rw [trial] at start; cases start
    | some pay =>
      rw [trial] at start
      obtain ⟨_,_,made,bound⟩ := Flow.Runs.bind_iff.mp start
      obtain ⟨_,act,done⟩ := seq_iff.mp bound
      obtain ⟨lex,rfl⟩ := binding_iff.mp act
      cases done
      obtain ⟨actual,fresh⟩ := TemporalFields.create_iff.mp made
      exact ⟨construct_iff.mp trial,read,actual,fresh,lex⟩
  · rintro ⟨source,read,actual,fresh,lex⟩
    rw [construct_iff.mpr source]
    exact ⟨read,Flow.Runs.bind_iff.mpr ⟨_,_,TemporalFields.create_iff.mpr ⟨actual,fresh⟩,
      seq_iff.mpr ⟨_,binding_iff.mpr ⟨lex,rfl⟩,.done⟩⟩⟩

theorem retained (fresh : w.Created r.prototype v i u) : Saved r u v i :=
  ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩

def compile (strict : Bool) (r : Realm) (fn : ObjectId) (p : TemporalStringPrecision.Program) :
    Code S (Payload × ObjectId × World S) :=
  (beginCall strict r p).bind fun (v,i) =>
    .read fun u => seq (series strict r fn v i p.steps) (.done (v,i,u))

theorem run_iff :
    Flow.Runs sys (compile strict r fn p) w (v,i,u) t ↔ Executed strict r fn w p v i u t := by
  rw [compile,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,make,tail⟩
    obtain ⟨source,read,actual,fresh,lex⟩ := begin_iff.mp make
    obtain ⟨_,steps,done⟩ := seq_iff.mp (Flow.Runs.read_iff.mp tail)
    cases done
    have sequence := series_iff.mp steps
    obtain ⟨_,_,_,ext,saved,_⟩ := frame (retained fresh) sequence
    exact ⟨source,read,actual,fresh,lex,sequence,saved,World.append fresh.2.2.2.2.2.2 ext⟩
  · intro h
    exact ⟨(v,i),u,begin_iff.mpr ⟨h.source,h.path,h.created,h.fresh,h.lexical⟩,
      Flow.Runs.read_iff.mpr (seq_iff.mpr ⟨_,series_iff.mpr h.sequence,.done⟩)⟩

theorem execution_iff :
    TemporalWorld.Trace (compile strict r fn p) w (v,i,u) t ↔ Executed strict r fn w p v i u t :=
  TemporalWorld.trace_iff.trans run_iff

theorem unique {v' : Payload} {i' : ObjectId} {u' : World S}
    (h : Executed strict r fn w p v i u t) (k : Executed strict r fn w p v' i' u' z) :
    (v,i,u) = (v',i',u') ∧ t = z :=
  TemporalWorld.unique (execution_iff.mpr h) (execution_iff.mpr k)

end JsProof.Test262.TemporalStringPrecisionComposition
