import Test262TemporalChainEntries

/-!
Read the original fields on the post-enumeration heap. Date construction
uses just the single result argument. The script's lexical bindings and
every earlier date allocation survive every call in this invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open TopLevel (Env)
open TemporalTypes (Stored Seen)

def Bag (r : Host) (p : Params) (f : Fields) (i : ObjectId) (w : World S) :=
  Stored r.base (TemporalMerge.bag (origin p f)) i w

structure Row (strict : Bool) (r : Host) (p : Params) (xs : List Assertion)
    (name : String) (ref : ObjectId) (fields : Fields)
    (e : Env) (w : World S) (s : Calendars) (z : Env) (u : World S) (later : Calendars) : Prop where
  source : Bag r p fields ref w
  factory : TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory
  arguments : ∀ part, Seen w ref part (origin p fields part)
  construct : ∃ a i v t, Entry strict e name ref a ∧
    Resolved (fields.prepare p.system.eras p.kind) p.system p.kind v ∧
    (v.read p.system p.kind).era.isSome ∧
    w.create r.prototype (v.payload p.kind) = some (i,t) ∧
    World.Created w r.prototype (v.payload p.kind) i t ∧
    At r p v t (put s i p.system) i ∧ Bind strict a i ∧
    Runs strict r p v i xs i v a t (put s i p.system) z u later

variable {S : Type} {p : Params} {r : Host} {w : World S} {e : Env} {s : Calendars}
  {fields : Fields} {ref : ObjectId} {xs : List Assertion}

theorem row (strict : Bool) (label : String) (tableId : ObjectId)
    (live : Live r p w) (bag : Bag r p fields ref w)
    (vars : Vars (names xs) e) (loc : e.locals = (scope p tableId).locals)
    (ok : checkRow p xs fields) :
    ∃ z u later, Row strict r p xs label ref fields e w s z u later ∧
      Vars (names xs) z ∧ z.locals = e.locals ∧ Extension w s u later := by
  cases answer : createDate p.system p.kind fields with
  | none => simp only [checkRow,answer] at ok; contradiction
  | some v =>
    simp only [checkRow,answer] at ok
    obtain ⟨era,passed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,assign,active,sameLocals⟩ := entry strict label ref vars
    have built := (Civil.created answer).2
    obtain ⟨i,t,made,new⟩ := World.created w r.prototype built.projection.valid
    have keep := grow new.2.2.2.2.2.2 s p.system new.2.1
    have position := allocated r s built new
    have mem : ∀ a ∈ xs, key a.edit.name ∈ names xs :=
      fun _ h => .tail _ (.tail _ (key_member h))
    obtain ⟨z,u,later,steps,final,locs,ex⟩ :=
      runs strict (live.keep keep.kept) position position built.read.1 active mem passed
    refine ⟨z,u,later,⟨bag,live.lookup strict,?_,
      ⟨a,i,v,t,assign,built,era,made,new,position,bind strict p tableId i (sameLocals.trans loc),steps⟩⟩,
      final,locs.trans sameLocals,keep.trans ex⟩
    intro part
    have h := TemporalTypes.Stored.read bag live.clean part
    rw [TemporalMerge.lookup] at h
    exact h

end JsProof.Test262.TemporalChain
