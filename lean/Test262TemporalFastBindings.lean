import Test262TemporalFastCompute

/-!
Allocate all outer comparison operands once, in source order. Subsequent callbacks
resolve each name in this environment. Slot contents and identity survive
the allocation of getters and fresh conversions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

open TemporalInvalid (Fixture appropriate)

abbrev Scope := List Fixture

def find (k : String) : Scope → Option Input
  | [] => none
  | ref :: rest => if ref.name = k then some ref.input else find k rest

def installed (f : Family) (xs : Scope) := xs.all (fun x => appropriate f x.input)

abbrev Env := String → Option ObjectId

def bind (ref : Fixture) (i : ObjectId) (e : Env) : Env :=
  fun k => if ref.name = k then some i else e k

inductive Initialize (r : Realm) : World S → Scope → Env → World S → Prop where
  | nil : Initialize r w [] (fun _ => none) w
  | cons : TemporalInvalid.New r w ref.input i u → Initialize r u rest e z →
      Initialize r w (ref::rest) (bind ref i e) z

def Frame (r : Realm) (w : World S) (f : Family) (xs : Scope) (e : Env) :=
  ∀ k a, find k xs = some a →
    ∃ i, e k = some i ∧ Ready r w f i ∧ w.internal i = a.evaluate

variable {S : Type} {r : Realm} {w u t : World S} {i : ObjectId}
  {f : Family} {xs : Scope} {e : Env}

theorem Frame.more (h : Frame r w f xs e) (later : w.extendsHeap t) : Frame r t f xs e := by
  intro k a hit
  obtain ⟨i,slot,ready,value⟩ := h _ _ hit
  obtain ⟨_,_,_,_,node⟩ := id ready
  exact ⟨i,slot,ready.preserved later,(later.2 _ _ node).2.trans value⟩

theorem content {a : Input} (made : TemporalInvalid.New r w a i u)
    (later : u.extendsHeap t) : t.internal i = a.evaluate := by
  obtain ⟨_,computed,_,_,created⟩ := made
  exact ((later.2 _ _ created.2.2.1).2.trans created.2.2.2.1).trans computed.symm

theorem establish (r : Realm) (w : World S) (ok : installed f xs = true) :
    ∃ e t, Initialize r w xs e t ∧ Frame r t f xs e ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,_,.nil,(fun _ _ h => by cases h),World.unchanged _⟩
  | cons ref rest ih =>
    rw [installed,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨i,u,made,ready,wu⟩ := TemporalInvalid.new_value r w ok.1
    obtain ⟨e,t,done,ctx,ut⟩ := ih u ok.2
    refine ⟨_,_,.cons made done,?_,World.append wu ut⟩
    intro k a hit
    rw [find] at hit
    simp only [bind]
    split at hit
    next eq =>
      cases hit
      exact ⟨_,ite_eq_left eq,ready.preserved ut,content made ut⟩
    next ne =>
      rw [ite_eq_right ne]
      exact ctx k a hit

end JsProof.Test262.TemporalFast
