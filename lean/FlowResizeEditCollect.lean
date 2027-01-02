import FlowResizeEditScan

/-! Construct the source iterator execution from the scalar scan.
The fuel bound is the number of live elements plus the final pull. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResize (collect pull row)
open IteratorResizeEdit (plan numbers gathered gather)
open Values (Datum)
open Flow.Linear (require_iff)
variable {x : IteratorResize.State} {fuel : Nat} {pre xs : List Datum}

theorem collected (enough : s.size < x.index + fuel)
    (seen : numbers x.rev.reverse = some pre) (same : x.memory = s)
    (run : Runs machine (scan x.index xs) s () s) (notPast : x.index ≤ s.size) :
    ∃ final, collect (plan s.size) fuel x = some (.complete,final) ∧
      numbers final.rev.reverse = some (pre ++ xs) := by
  induction xs generalizing x fuel pre with
  | nil =>
    obtain _ | fuel := fuel
    · exact (Nat.not_lt_of_ge notPast enough).elim
    rw [scan,Runs.read_iff,require_iff] at run
    refine ⟨x,?_,by rw [List.append_nil];exact seen⟩
    rw [collect,pull,same]
    dsimp only [plan]
    rw [fixed_length]
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge run.1)]
  | cons v vs ih =>
    obtain _ | fuel := fuel
    · exact (Nat.not_lt_of_ge notPast enough).elim
    rw [scan,Runs.read_iff,require_iff,require_iff] at run
    obtain ⟨live,rfl,rest⟩ := run
    let n := s.cell x.index
    have added : numbers (x.push (.item n)).rev.reverse = some (pre ++ [.number (.ofNat n)]) := by
      rw [IteratorResize.State.push,List.reverse_cons]
      exact snoc seen n
    have budget : s.size < (x.push (.item n)).index + fuel := by
      change s.size < x.index + 1 + fuel
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact enough
    obtain ⟨final,ok,vals⟩ := ih budget added same rest live
    rw [List.append_assoc] at vals
    refine ⟨final,?_,vals⟩
    rw [collect,pull,same]
    dsimp only [plan]
    rw [fixed_length]
    dsimp only
    rw [ite_eq_left live]
    change collect (plan s.size) fuel (x.push (.item (s.cell (0+x.index)))) = _
    rw [Nat.zero_add]
    exact ok

theorem scan_iff (image : Image e le s b) :
    Trace (scan 0 xs) s () s ↔ IteratorResizeEdit.Gathered e le s b xs := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · intro run
    have budget : s.size < 0+9 := Nat.lt_succ_of_le image.bound
    obtain ⟨t,done,eq⟩ := collected (x:={memory:=s}) (pre:=[]) budget rfl rfl run (Nat.zero_le _)
    apply gathered image
    rw [gather,IteratorResize.run,done]
    exact decide_eq_true eq
  · intro h
    obtain ⟨t,last,tr,eq⟩ := h.records
    obtain ⟨ys,run,vals⟩ := project (pre:=[]) image tr rfl rfl
    have same : xs = ys := Option.some.inj (eq.symm.trans vals)
    cases same
    exact run

end JsProof.Test262.ResizeEdit
