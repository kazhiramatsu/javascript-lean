import Test262TemporalDurationReuseBorrow

/-!
Allocate each named fields object exactly once. The binding and the original object remain available under all later extensions of the heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationReuse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalRelations (Bound Declare Initialized Pending)
open TopLevel (Env)
open TemporalFieldCopy (Bag Stored Collected Changed Receiver Home build order realm site change)

structure Definition where
  name : String
  fields : Bag
  deriving Lean.ToExpr

def lookup (name : String) : List Definition → Option Bag
  | [] => none
  | q::qs => if name = q.name then some q.fields else lookup name qs

def labels (defs : List Definition) := defs.map (fun d => key d.name)

def Available (e : Env) (w : World S) (defs : List Definition) :=
  ∀ n fields, lookup n defs = some fields →
    ∃ j, Bound false e (key n) j ∧ Stored realm fields j w

def Preserve (e f : Env) := ∀ {k i}, Bound false e k i → Bound false f k i

inductive Install (strict : Bool) : Env → World S → List Definition → Env → World S → Prop where
  | nil : Install strict e w [] e w
  | cons {e f h : Env} {d : Definition} {w z : World S} :
      w.heap.node w.heap.nodes.length = none →
      Initialized (.script strict) false e (key d.name) w.heap.nodes.length f →
      Install strict f (w.push (build realm d.fields) none) ds h z →
      Install strict e w (d::ds) h z

variable {S : Type} {w t u z : World S} {i j b : ObjectId}
  {xs : Bag} {x y : Payload} {strict : Bool} {env f : Env} {source : Key}
variable {ds : List Definition} {ks : List Key}

theorem Available.more (a : Available env w ds) (keep : Preserve env f)
    (ext : w.extendsHeap t) : Available f t ds := by
  intro n fields hit
  obtain ⟨j,bound,s⟩ := a n fields hit
  exact ⟨j,keep bound,stored s ext⟩

theorem install (strict : Bool) (w : World S)
    (pending : Pending false env (labels ds ++ ks)) :
    ∃ f z, Install strict env w ds f z ∧ Available f z ds ∧
      Preserve env f ∧ Pending false f ks ∧ f.target = env.target ∧ w.extendsHeap z := by
  induction ds generalizing env w with
  | nil =>
    refine ⟨_,_,.nil,?_,fun b => b,pending,rfl,World.unchanged _⟩
    intro n fields hit
    cases hit
  | cons d ds ih =>
    obtain ⟨fresh,node,slot,ext⟩ := World.push_state w (build realm d.fields) none
    obtain ⟨e,init,p⟩ := TemporalRelations.Pending.start (.script strict)
      (ks := labels ds ++ ks) (k := key d.name) pending w.heap.nodes.length
    obtain ⟨f,z,tail,table,keep,next,eq,last⟩ := ih _ p
    refine ⟨_,_,.cons fresh init tail,?_,fun b => keep (init.keeps b),
      next,eq.trans init.target,World.append ext last⟩
    intro n fields hit
    rw [lookup] at hit
    split at hit
    · subst n
      cases hit
      exact ⟨_,keep init.now,stored ⟨node,slot⟩ last⟩
    · exact table _ _ hit

end JsProof.Test262.TemporalDurationReuse
