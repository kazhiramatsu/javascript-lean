import FlowBindStages

/-! A construction path is a derivation over internal slots, independent
of any evaluator budget. A well-ordered heap lets us execute every path.
The defining inequality follows from allocation order at each bind. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Construction
open Objects.BoundForward (redirected)

variable {m : Module} {h : Heap} {s t : World} {sys : Machine}
  {i j nt n : Nat} {b : BoundFunction} {r : Exit Route} {args : List Val}

theorem wrapper_iff : classify m h i = .wrapper b ↔ Binding.Present m h i b := by
  constructor
  · intro tag
    unfold classify at tag
    cases f : Module.functionAt m i with
    | some => rw [f] at tag; cases tag
    | none =>
      rw [f] at tag
      cases k : Module.nativeAt m i with
      | some pair =>
        obtain ⟨name,method⟩ := pair
        rw [k] at tag
        cases method <;> cases tag
      | none =>
        rw [k] at tag
        cases c : closureAt h i with
        | some fn =>
          rw [c] at tag
          dsimp only at tag
          cases md : fn.mode <;> rw [md] at tag <;> first
            | cases tag
            | dsimp only at tag; split at tag <;> cases tag
        | none =>
          rw [c] at tag
          cases w : boundAt h i with
          | none =>
            rw [w] at tag
            dsimp only at tag
            split at tag <;> cases tag
          | some fn =>
            rw [w] at tag
            cases tag
            refine ⟨?_,c,w⟩
            rw [Module.callableAt,f,k]
            rfl
  · intro hit
    obtain ⟨f,k⟩ := Module.dynamic hit.fresh
    rw [classify,f,k,hit.free,hit.hit]

def Ordered (h : Heap) : Prop :=
  ∀ j b, boundAt h j = some b → b.target < j

theorem ordered_initial (m : Module) : Ordered (Module.initial m).heap := by
  intro j b hit
  cases hit

theorem Ordered.install (ok : Ordered h) (lower : b.target < i) :
    Ordered (Binding.register i b h) := by
  intro j p eq
  by_cases same : j = i
  · cases same
    rw [Binding.registered] at eq
    cases eq
    exact lower
  · exact ok _ _ (by
      change Slots.findBound j ((_,_) :: _) = _ at eq
      rw [Slots.findBound,ite_eq_right same] at eq
      exact eq)

inductive Path (m : Module) (h : Heap) : Nat → Nat → List Val → Exit Route → Prop where
  | base {i nt prior} (hit : classify m h i = .base) :
      Path m h i nt prior (.ok ⟨i,nt,prior,false⟩)
  | derived {i nt prior} (hit : classify m h i = .derived) :
      Path m h i nt prior (.ok ⟨i,nt,prior,true⟩)
  | other {i nt prior} (hit : classify m h i = .other) :
      Path m h i nt prior (.error .typeError)
  | link {i nt b prior r} (hit : Binding.Present m h i b)
      (tail : Path m h b.target (redirected i b.target nt) (b.args ++ prior) r) :
      Path m h i nt prior r

theorem route_sound (ok : route m h n i nt args = some r) : Path m h i nt args r := by
  induction n generalizing i nt args with
  | zero => cases ok
  | succ n ih =>
    rw [route] at ok
    cases tag : classify m h i with
    | base => rw [tag] at ok; cases ok; exact .base tag
    | derived => rw [tag] at ok; cases ok; exact .derived tag
    | other => rw [tag] at ok; cases ok; exact .other tag
    | wrapper w => rw [tag] at ok; exact .link (wrapper_iff.mp tag) (ih ok)
    | missing => rw [tag] at ok; cases ok

theorem Path.run (p : Path m h i nt args r) (ordered : Ordered h) (enough : i < n) :
    route m h n i nt args = some r := by
  induction p generalizing n with
  | base hit => cases n with
    | zero => cases enough
    | succ n => rw [route,hit]
  | derived hit => cases n with
    | zero => cases enough
    | succ n => rw [route,hit]
  | other hit => cases n with
    | zero => cases enough
    | succ n => rw [route,hit]
  | link hit _ ih => cases n with
    | zero => cases enough
    | succ n =>
      rw [route,wrapper_iff.mpr hit]
      exact ih (Nat.lt_of_lt_of_le (ordered _ _ hit.hit) (Nat.le_of_lt_succ enough))

theorem resolve_iff (ordered : Ordered h) :
    resolve m h i nt = some r ↔ Path m h i nt [] r :=
  ⟨route_sound,fun p => p.run ordered (Nat.lt_succ_self _)⟩

theorem checked_iff :
    Runs sys (checked m i nt) s r t ↔ resolve m s.heap i nt = some r ∧ t = s := by
  rw [checked,Runs.read_iff]
  cases found : resolve m s.heap i nt with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some v =>
    constructor
    · intro ok
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp ok
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      exact .done

theorem checked_path (ordered : Ordered s.heap) :
    Runs sys (checked m i nt) s r t ↔ Path m s.heap i nt [] r ∧ t = s :=
  checked_iff.trans (and_congr_left (fun _ => resolve_iff ordered))

theorem declared {fn : Decl} (hit : Module.functionAt m i = some fn) :
    Runs sys (checked m i nt) s (.ok ⟨i,nt,[],false⟩) s := by
  apply checked_iff.mpr
  refine ⟨?_,rfl⟩
  rw [resolve,route,classify,hit]

theorem Path.self (hit : Binding.Present m h i b)
    (tail : Path m h b.target b.target (b.args ++ args) r) :
    Path m h i i args r := by
  apply Path.link hit
  rw [redirected,ite_eq_left rfl]
  exact tail

theorem Path.foreign (hit : Binding.Present m h i b) (different : nt ≠ i)
    (tail : Path m h b.target nt (b.args ++ args) r) :
    Path m h i nt args r := by
  apply Path.link hit
  rw [redirected,ite_eq_right different]
  exact tail

end JsProof.Flow.Construction
