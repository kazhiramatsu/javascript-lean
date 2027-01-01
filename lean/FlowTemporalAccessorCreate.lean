import FlowTemporalAccessorInput

/-!
Each access starts with a separate lookup, argument conversion and
allocation. Keep the fresh object identity and the same payload available
to the continuation. No observation of the getter is needed at this stage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open TemporalWorld

def build (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (a : Row) :
    Code S (ObjectId × Payload) :=
  seq (ensure (decide (a.site = s))) <|
    seq (resolve strict r a.input) <|
      match convert a.input with
      | none => .blocked "invalid Temporal argument"
      | some y => (TemporalFields.create r.proto y).bind fun j => .done (j,y)

structure Made (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (a : Row)
    (w t : World S) (i : ObjectId) (v : Payload) : Prop where
  site : a.site = s
  resolved : Lookup strict r w a.input
  converted : Converted a.input v
  create : w.create r.proto v = some (i,t)
  fresh : World.Created w r.proto v i t

theorem build_iff : Flow.Runs sys (build strict r s a) w (i,v) t ↔
    Made strict r s a w t i v := by
  rw [build,seq_iff]
  constructor
  · rintro ⟨_,check,rest⟩
    obtain ⟨matchesSite,rfl⟩ := ensure_iff.mp check
    obtain ⟨_,findIt,make⟩ := seq_iff.mp rest
    obtain ⟨resolved,rfl⟩ := resolve_iff.mp findIt
    cases eq : convert a.input with
    | none => rw [eq] at make; cases make
    | some y =>
      rw [eq] at make
      obtain ⟨j,u,start,done⟩ := Flow.Runs.bind_iff.mp make
      cases done
      have result := TemporalFields.create_iff.mp start
      exact ⟨of_decide_eq_true matchesSite,resolved,convert_iff.mp eq,result.1,result.2⟩
  · intro h
    refine ⟨_,ensure_iff.mpr ⟨decide_eq_true h.site,rfl⟩,
      seq_iff.mpr ⟨_,resolve_iff.mpr ⟨h.resolved,rfl⟩,?_⟩⟩
    rw [convert_iff.mpr h.converted]
    exact Flow.Runs.bind_iff.mpr
      ⟨_,_,TemporalFields.create_iff.mpr ⟨h.create,h.fresh⟩,.done⟩

theorem Made.later (made : Made strict r s a w t i v) : w.extendsHeap t :=
  made.fresh.2.2.2.2.2.2

theorem Made.getter (made : Made strict r s a w t i v) (live : Live r s w)
    (expected : Projection.read v s.field = some a.expected) :
    Obtained r s t i a.expected :=
  obtained (live.later made.later) made.fresh
    (made.converted.spec.1.trans (congrArg Site.family made.site)) expected

end JsProof.Test262.TemporalAccessorComposition
