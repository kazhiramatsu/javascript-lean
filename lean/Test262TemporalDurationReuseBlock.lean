import Test262TemporalDurationReuseCalls

/-!
Each declaration constructs a separate receiver. All initialized lexical cells and their corresponding branded values survive the rest of the program.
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

structure Block where
  name : String
  args : List Literal
  updates : List Update
  deriving Lean.ToExpr

def Block.src (g : Family) (d : Block) : Input := ⟨g,d.args⟩

def names (bs : List Block) := bs.map (fun d => key d.name)

def checkBlock (ds : List Definition) (g : Family) (d : Block) :=
  match (d.src g).evaluate with
  | none => false
  | some x => !d.updates.isEmpty && d.updates.all (checkOne ds x)

structure Constructed (strict : Bool) (g : Family) (d : Block)
    (w : World S) (i : ObjectId) (x : Payload) (t : World S) : Prop where
  base : TemporalBuiltin.Resolved strict w.heap realm.root realm.ctor (.ctor g.name)
  arguments : (d.src g).Valid x
  allocated : w.Created realm.prototype x i t
  receiver : Receiver t i x

inductive Blocks (strict : Bool) (g : Family) : Env → World S → List Block → Env → World S → Prop where
  | done : Blocks strict g e w [] e w
  | next {e f h : Env} {d : Block} {w t u z : World S} :
      Constructed strict g d w i x t →
      Initialized (.script strict) false e (key d.name) i f →
      Calls strict f (key d.name) i x t d.updates u →
      Blocks strict g f u bs h z →
      h.read (.script strict) (key d.name) = some (.object i) →
      Receiver z i x → Blocks strict g e w (d::bs) h z

variable {S : Type} {w t u z : World S} {i j b : ObjectId}
  {xs : Bag} {x y : Payload} {strict : Bool} {env f : Env} {source : Key}
variable {ds : List Definition} {g : Family} {d : Block} {bs : List Block}

theorem construct (strict : Bool) (home : Home g w)
    (ok : checkBlock ds g d = true) :
    ∃ i x t, Constructed strict g d w i x t ∧ d.updates.all (checkOne ds x) = true := by
  unfold checkBlock at ok
  cases eq : (d.src g).evaluate with
  | none => rw [eq] at ok; cases ok
  | some x =>
    rw [eq] at ok
    have valid := TemporalConstruct.valid eq
    obtain ⟨i,t,_,made⟩ := World.created w realm.prototype valid.2.2.2
    have live := home.more made.2.2.2.2.2.2
    have same : x.family = g := valid.2.2.1
    rw [← same] at live
    have ready : Receiver t i x :=
      ⟨live,⟨x,made.2.2.2.1,rfl,made.1,made.2.2.1⟩,made.2.2.2.1⟩
    exact ⟨_,_,_,⟨TemporalBuiltin.resolved strict (.ctor home.method.first),valid,made,ready⟩,
      (Bool.and_eq_true_iff.mp ok).2⟩

theorem blocks (strict : Bool) (home : Home g w)
    (tab : Available env w ds) (pending : Pending false env (names bs))
    (ok : bs.all (checkBlock ds g) = true) :
    ∃ f z, Blocks strict g env w bs f z ∧ Preserve env f ∧
      f.target = env.target ∧ w.extendsHeap z := by
  induction bs generalizing env w with
  | nil => exact ⟨_,_,.done,fun h => h,rfl,World.unchanged _⟩
  | cons d bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨i,x,t,c,ready⟩ := construct strict home ok.1
    have wt := c.allocated.2.2.2.2.2.2
    obtain ⟨f,init,p⟩ := TemporalRelations.Pending.start (.script strict)
      (ks := names bs) (k := key d.name) pending i
    have table := tab.more (f := f) (fun b => init.keeps b) wt
    obtain ⟨u,ran,tu,same⟩ := calls strict table c.receiver init.now ready
    have wu := World.append wt tu
    obtain ⟨h,z,tail,keep,target,ext⟩ := ih (home.more wu) (table.more (fun a => a) tu) p ok.2
    exact ⟨_,_,.next c init ran tail ((keep init.now).read _) (same.more ext),
      fun a => keep (init.keeps a),target.trans init.target,World.append wu ext⟩

end JsProof.Test262.TemporalDurationReuse
