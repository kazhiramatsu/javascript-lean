import Test262StatementPairCore

/-!
Bidirectional characterization of the projections. The staged runner agrees with StatementList composition, including the strict directive and the empty completion case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

/-- The effect of the last item, including an arrow allocated on the
left of a comma. The object survives even when its value is discarded. -/
def Produces (s : Frame) (z : Last) (v : Option V) (u : Frame) : Prop :=
  match z with
  | .block => v = none ∧ u = s
  | .labelled n => v = some (num n) ∧ u = s
  | .bindings n => v = some (num n) ∧ group s n = some u
  | .array item => ∃ i, v = some (.object i) ∧ u = {s with heap := u.heap} ∧
      ArrowBindings.ArrayResult s.heap (Last.elements item) i u.heap
  | .arrow b n => v = some (allocate b n s).1 ∧ u = (allocate b n s).2
  | .comma n m => v = some (num m) ∧ u = (allocate false n s).2

theorem produces_iff {s z v u place} :
    Last.run place s z = some (v,u) ↔ Produces s z v u := by
  cases z with
  | array item =>
    constructor
    · intro ok
      obtain ⟨⟨i,h⟩,arr,out⟩ := unpack ok
      cases out
      exact ⟨i,rfl,rfl,ArrowBindings.array_iff.mp arr⟩
    · rintro ⟨i,rfl,shape,arr⟩
      exact repack (ArrowBindings.array_iff.mpr arr)
        (congrArg (fun t => some (some (Objects.Value.object i),t)) shape.symm)
  | bindings n =>
    constructor
    · intro ok
      obtain ⟨t,init,_⟩ := unpack (show (do
        let t ← group s n
        let v ← t.env.read place.goal (key "b")
        pure (some v,t)) = some (v,u) from ok)
      cases Option.some.inj ((binds init place).symm.trans ok)
      exact ⟨rfl,init⟩
    · rintro ⟨rfl,init⟩
      exact binds init place
  | block | labelled | arrow | comma =>
    constructor
    · intro ok
      cases ok
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      rfl

abbrev Action := TryFlow.Action Frame V

def initialValue (place : Place) : Action := fun s => some (.normal place.seed,s)

def Head.action (a : Head) : Action := fun s => do
  pure (.normal a.slot,← a.run s)

def Last.action (place : Place) (z : Last) : Action := fun s => do
  let (v,t) ← z.run place s
  pure (.normal v,t)

def statements (place : Place) (p : Program) : Action :=
  BlockAbrupt.follow (BlockAbrupt.follow (initialValue place) p.first.action) (p.last.action place)

theorem appended {a b : Action} {s t u x y}
    (one : a s = some (.normal x,t)) (two : b t = some (.normal y,u)) :
    BlockAbrupt.follow a b s = some (.normal (carry x y),u) := by
  cases x <;> cases y <;> exact BlockAbrupt.follow_iff.mpr (.more one two)

theorem Ran.statements {place p s v u} (ok : Ran place p s v u) :
    ∃ e, prepare place p s = some e ∧
      StatementPair.statements place p e = some (.normal v,u) := by
  obtain ⟨e,t,x,a,b,c,rfl⟩ := ok
  have head : p.first.action e = some (.normal p.first.slot,t) := repack b rfl
  have last : p.last.action place t = some (.normal x,u) := repack c rfl
  exact ⟨e,a,appended (appended (a := initialValue place) (s := e) (x := place.seed)
    rfl head) last⟩

theorem Ran.empty_iff {place p s v u} (ok : Ran place p s v u) :
    v = none ↔ p.last = .block ∧ p.first.slot = none ∧ place.seed = none := by
  obtain ⟨_,t,x,_,_,done,rfl⟩ := ok
  cases x with
  | none =>
    obtain ⟨a,_⟩ := only_empty done
    rw [a]
    unfold Place.prior
    cases p.first.slot <;> cases place.seed <;> simp only [carry,Option.orElse,reduceCtorEq,
      and_self, and_true, true_and, iff_self]
  | some y =>
    constructor
    · intro bad; cases bad
    · rintro ⟨e,_,_⟩
      rw [e] at done
      cases done

theorem Ran.keep {place a s v u} (ok : Ran place ⟨a,.block⟩ s v u) :
    v = place.prior a := by
  obtain ⟨_,_,x,_,_,done,rfl⟩ := ok
  cases done
  rfl

end JsProof.Test262.StatementPair
