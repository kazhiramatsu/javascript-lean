import Test262TemporalPrimitiveOptionsOperand

/-!
Classify failures by their first abrupt operation. The evaluation
of a fresh expression uses the existing Temporal invocation rules.
An early missing-field error cannot be justified by a later options
check. Repeated calls preserve the same pre-bound operands.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}

inductive Attempted (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site) (i : ObjectId)
    (w : World S) (x : V) : Operand → World S → Prop where
  | fresh {form t} : TemporalTypes.Invoke strict true r e s i ⟨form,.type⟩ x w t →
      Attempted strict r e s i w x (.expression form) t
  | clock {n j u t} : s.op = .fromString → s.family = .time →
      TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target → r.calls r.fn = true →
      j = w.heap.nodes.length → u = w.push (hours r n) none → Missing r n u j →
      TemporalTypes.Caught r e u t .type → Attempted strict r e s i w x (.hours n) t
  | prepared {arg u t} :
      TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target → r.calls r.fn = true →
      (s.op.proto = true → TemporalInvalid.MemberLookup r s w i) →
      (s.op.proto = true → TemporalInvalid.Enters s w i (arg.vector ++ [x])) →
      ReadBefore r s w arg u → TemporalTypes.Terminated s x u .proceed .type →
      TemporalTypes.Caught r e u t .type → Attempted strict r e s i w x arg t

theorem atOptions (strict : Bool) (ctx : Context r e s w i) (bad : wrong (parameter s) x = true)
    (before : ReadBefore r s w d u) (ext : w.extendsHeap u) :
    ∃ t, Attempted strict r e s i w x d t ∧ w.extendsHeap t := by
  obtain ⟨t,raised,grow⟩ := TemporalTypes.caught (ctx.global.preserved ext) .type
  exact ⟨_,.prepared (ctx.global.site.resolved strict) ctx.global.site.callable
    (fun member => (ctx.receiver member).method ctx.global.site member)
    (fun member => TemporalInvalid.enters (ctx.receiver member) _) before
    (TemporalTypes.terminates u bad .proceed) raised,World.append ext grow⟩

theorem attempt (strict : Bool) (ctx : Context r e s w i) (bad : wrong (parameter s) x = true)
    (valid : Valid r s w d) : ∃ t, Attempted strict r e s i w x d t ∧ w.extendsHeap t := by
  cases valid with
  | literal ok =>
    obtain ⟨t,done,ext⟩ := TemporalTypes.invoke strict true ctx ok bad (fun h => by cases h)
    exact ⟨t,.fresh done,ext⟩
  | hours m f _ =>
    obtain ⟨j,u,id,made,none,ext⟩ := missing r w _ ctx.clean
    obtain ⟨t,raised,grow⟩ := TemporalTypes.caught (ctx.global.preserved ext) .type
    exact ⟨t,.clock m f (ctx.global.site.resolved strict) ctx.global.site.callable
      id made none raised,World.append ext grow⟩
  | other m h =>
    obtain ⟨u,copy,ext⟩ := TemporalInvalid.before false h
    exact atOptions strict ctx bad (.diff m h copy) ext
  | fields m f _ check bag =>
    exact atOptions strict ctx bad (.fields m f bag (TemporalTypes.access bag ctx.clean check))
      (World.unchanged _)
  | string m f parse =>
    exact atOptions strict ctx bad (.string m f parse) (World.unchanged _)
  | existing m f h =>
    exact atOptions strict ctx bad (.existing m f h) (World.unchanged _)

def Each (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site)
    (i : ObjectId) (d : Operand) (x : V) (w t : World S) := Attempted strict r e s i w x d t

theorem each (strict : Bool) (ctx : Context r e s w i) (valid : Valid r s w d)
    (seen : Available w a l.length 0 l) (bad : l.all (wrong (parameter s)) = true) :
    ∃ t, Walk (Each strict r e s i d) a l.length w 0 l t ∧ w.extendsHeap t :=
  TemporalTypes.walk _ _ seen
    (fun _ _ later no => attempt strict (ctx.preserved later) no (valid.keep later)) bad

end JsProof.Test262.TemporalPrimitiveOptions
