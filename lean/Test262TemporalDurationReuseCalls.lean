import Test262TemporalDurationReuseInstall

/-!
Prove every receiver and argument read in evaluation order, including repeated calls that borrow an object already used with another receiver.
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

structure Update where
  argument : String
  fn : TemporalHelpers.Helper
  expected : List Literal
  deriving Lean.ToExpr

def checkOne (ds : List Definition) (x : Payload) (q : Update) : Bool :=
  match lookup q.argument ds with
  | none => false
  | some xs => match change x xs with
    | none => false
    | some y => TemporalHelpers.check y q.fn q.expected

inductive Calls (strict : Bool) (e : Env) (src : Key) (i : ObjectId) (x : Payload) :
    World S → List Update → World S → Prop where
  | nil : Calls strict e src i x w [] w
  | next {w t z : World S} {q : Update} :
      e.read (.script strict) src = some (.object i) →
      e.read (.script strict) (key q.argument) = some (.object b) →
      Borrowed strict w i x b xs j y t →
      TemporalHelpers.Matches y q.fn q.expected →
      Calls strict e src i x t qs z →
      Calls strict e src i x w (q::qs) z

variable {S : Type} {w t u z : World S} {i j b : ObjectId}
  {xs : Bag} {x y : Payload} {strict : Bool} {env f : Env} {source : Key}
variable {ds : List Definition} {qs : List Update} {q : Update}

theorem one (strict : Bool) (tab : Available env w ds) (h : Receiver w i x)
    (ok : checkOne ds x q = true) :
    ∃ b xs j y t, env.read (.script strict) (key q.argument) = some (.object b) ∧
      Borrowed strict w i x b xs j y t ∧ TemporalHelpers.Matches y q.fn q.expected := by
  unfold checkOne at ok
  cases hit : lookup q.argument ds with
  | none => rw [hit] at ok; cases ok
  | some xs =>
    rw [hit] at ok
    obtain ⟨b,bound,store⟩ := tab _ _ hit
    cases changed : change x xs with
    | none => simp only [changed] at ok; cases ok
    | some y =>
      simp only [changed] at ok
      obtain ⟨j,t,trace⟩ := borrow strict h store changed
      exact ⟨_,_,_,_,_,bound.read _,trace,TemporalHelpers.matches_check ok⟩

theorem calls (strict : Bool) (tab : Available env w ds) (h : Receiver w i x)
    (bound : Bound false env source i) (ok : qs.all (checkOne ds x) = true) :
    ∃ z, Calls strict env source i x w qs z ∧ w.extendsHeap z ∧ Receiver z i x := by
  induction qs generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _,h⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨b,xs,j,y,t,read,used,pass⟩ := one strict tab h ok.1
    obtain ⟨z,tail,ext,retained⟩ := ih (tab.more (fun a => a) used.frame) used.retained ok.2
    exact ⟨_,.next (bound.read _) read used pass tail,World.append used.frame ext,retained⟩

end JsProof.Test262.TemporalDurationReuse
