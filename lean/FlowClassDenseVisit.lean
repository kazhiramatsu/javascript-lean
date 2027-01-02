import FlowClassLinearPlug
import ObjectArrayDenseTrace

/-! Converse for the dense immutable forEach model. Every normal
    execution calls the callback on every slot. A predicate failure
    blocks that tick and cannot lead to a shorter accepting execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.DenseCallback
open Objects
open Objects.ArrayCallback
open Objects.ArrayCallback.Dense
variable {S : Type} {h : Objects.Heap S} {i fn k : ObjectId} {p : Objects.Value → Bool}
  {proto : Option ObjectId} {o : Objects.Object} {x : Objects.Value} {call : Calls S}
  {xs ys : List Objects.Value} {tr : Trail S}

theorem denied (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x) (no : p x = false) :
    (loop call i fn p xs.length).tick h {} k = none := by
  have offset : (loop call i fn p xs.length).window.index k = k := Nat.zero_add _
  rw [Objects.ArrayCallback.Loop.tick]
  dsimp only
  rw [offset,slot call fn p node bound idx hit]
  have blocked : (ops call fn p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩ =
      none := ite_eq_right (fun yes => Bool.noConfusion (no.symm.trans yes.2))
  change (((ops call fn p).invoke h ⟨.object fn,.undef,[x,indexValue k,.object i]⟩).bind _).map _ = _
  rw [blocked]
  rfl

theorem accepted (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (idx : k < xs.length) (hit : Arrays.slot (xs.map some) k = some x)
    (seen : (loop call i fn p xs.length).tick h {} k = some step) :
    p x = true ∧ step = ⟨event i fn k x,.normal (.more {}),h⟩ := by
  cases valid : p x
  · rw [denied node bound idx hit valid] at seen; cases seen
  exact ⟨rfl,Option.some.inj (seen.symm.trans (Dense.tick call fn node bound idx hit valid))⟩

theorem all_visited (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (left : Suffix xs k ys)
    (ran : Objects.ArrayCallback.Visits (loop call i fn p xs.length) h {} k tr) :
    ys.all p = true := by
  induction ys generalizing k tr with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨idx,hit,next⟩ := left.next
    cases ran with
    | done endPos => exact (endPos idx).elim
    | stop _ seen halt =>
      obtain ⟨_,rfl⟩ := accepted node bound idx hit seen
      cases halt
    | more _ seen step tail =>
      obtain ⟨yes,rfl⟩ := accepted node bound idx hit seen
      cases step
      rw [List.all_cons,yes,ih next tail]
      rfl

theorem required (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength)
    (done : Executes (ops call fn p) h (Dense.request i fn) tr) :
    xs.all p = true ∧ tr = ⟨.normal .undef,h,events i fn 0 xs⟩ := by
  have enter := prepared call fn p node bound
  have all : xs.all p = true := by
    cases done with
    | typeError bad | thrown bad => rw [enter] at bad; cases bad
    | ready begin body =>
      cases Option.some.inj (enter.symm.trans begin)
      exact all_visited node bound (Dense.start _) body
  exact ⟨all,done.deterministic (executes call fn node bound all)⟩

end JsProof.Flow.DenseCallback
