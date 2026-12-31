import Test262TemporalReplicaRead

/-!
Both source constants are declared before the first construction. The second initialization preserves the first binding. Resolve the factory in the extended heap, then retain both object identities until the final inequality assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t z : World S} {f : Family} {i j : ObjectId} {v : Payload}
variable {r : Realm} {a b : World S} {strict : Bool}
open TemporalBuiltin (Resolved resolved)
open TopLevel (Env)
open TopLevel.Constants (Initialized Declared)
variable {p : Program}

def Program.names (p : Program) := [key p.first,key p.second]

def check (p : Program) :=
  decide p.names.Nodup &&
  match p.input.evaluate with
  | none => false
  | some data => verify data p.expect

structure Checked (p : Program) : Prop where
  distinct : p.names.Nodup
  payload : ∃ v, p.input.Valid v ∧ verify v p.expect = true

theorem checked (ok : check p = true) : Checked p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨d,tests⟩ := ok
  cases hit : p.input.evaluate with
  | none => rw [hit] at tests; cases tests
  | some v =>
    rw [hit] at tests
    exact ⟨d,v,TemporalConstruct.valid hit,tests⟩

structure Trace (strict : Bool) (p : Program) (r : Realm) (global : Object)
    (e g h : Env) (w t a z : World S) (i j : ObjectId) (v : Payload) : Prop where
  declare : Declared strict p.names ⟨global,[]⟩ e
  ctor : Resolved strict w.heap r.root r.ctor (.ctor p.input.family.name)
  prototype : IntrinsicOwn.Reads w.heap r.ctor (key "prototype") (.object (r.proto p.input.family))
  conversion : p.input.Valid v
  allocation : w.create r.proto v = some (i,t)
  first : World.Created w r.proto v i t
  bindFirst : Initialized strict e (key p.first) (.object i) g
  method : Resolved strict t.heap r.root r.factory (.method p.input.family.name false "from")
  argument : g.read (.script strict) (key p.first) = some (.object i)
  factory : Duplicate r p.input.family t i v j a z
  bindSecond : Initialized strict g (key p.second) (.object j) h
  source : h.read (.script strict) (key p.first) = some (.object i)
  result : h.read (.script strict) (key p.second) = some (.object j)
  comparison : Compared r z i j v p.expect
  global : h.target = global
  preserved : w.extendsHeap z

def Executed (strict : Bool) (p : Program) (r : Realm) (global : Object) (w z : World S) :=
  ∃ e g h t a i j v, Trace strict p r global e g h w t a z i j v

theorem runs (strict : Bool) (global : Object) (live : Live r p.input.family w) (ok : Checked p) :
    ∃ z, Executed strict p r global w z := by
  obtain ⟨d,v,valid,test⟩ := ok
  obtain ⟨e,decl,target,pending,_⟩ := TopLevel.Constants.prepare
    (e := ⟨global,[]⟩) strict d (fun _ _ => rfl)
  obtain ⟨i,t,new,first⟩ := World.created w r.proto valid.2.2.2
  have wt := first.2.2.2.2.2.2
  obtain ⟨g,start,rest⟩ := TopLevel.Constants.start strict (.object i) d pending
  have tail := (List.nodup_cons.mp d).2
  obtain ⟨j,a,z,dup,tz⟩ := copied first valid.2.2.1
  obtain ⟨h,last,_⟩ := TopLevel.Constants.start strict (.object j) tail rest
  have ne : key p.second ≠ key p.first := by
    intro same
    have sep := (List.nodup_cons.mp d).1
    apply sep
    change key p.first ∈ [key p.second]
    rw [same]
    exact .head _
  have wz := World.append wt tz
  have final : Live r v.family z := by rw [valid.2.2.1]; exact live.later wz
  have seen := compared final (stable first tz) dup.made dup.fresh test
  exact ⟨z,e,g,h,t,a,i,j,v,decl,resolved _ (.ctor live.owner),
    IntrinsicOwn.HasSlot.read live.prototype,valid,new,first,start,
    resolved _ (.method (live.later wt).owner (live.later wt).factory),start.result,
    dup,last,(last.frame _ ne).trans start.result,last.result,seen,
    last.global.trans (start.global.trans target),wz⟩

end JsProof.Test262.TemporalReplica
