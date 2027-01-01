import JSiteReachStates
import JPreservationTransfer

/-!
Consequences for the original ES5 heap, environment and accessor vocabulary.
Later preserves the validity of saved references. It does not promise that
the contents of a property are unchanged or that a newly allocated
object itself meets all the global invariants.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {cfg : Input} {g q : Judgment} {base s x k : T}

theorem initialOK (input : Invariant.InputOK g) : Invariant.StateOK (initialState g) := by
  cases g with
  | javascript => exact Invariant.initial_state
  | _ => exact input.state

theorem Seen.protectedStores (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) : Protected (initialState g) s :=
  (h.kept table input).good (initialOK input)

theorem Seen.later (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) : Invariant.Later (initialState g) s :=
  (h.kept table input).later (initialOK input)

theorem Seen.reference (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : Invariant.Reference (initialState g) x) :
    Invariant.Reference s x := old.later (h.later table input)

theorem Seen.chain (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : Invariant.Chain (initialState g) x) :
    Invariant.Chain s x := old.later (h.later table input)

theorem Seen.context (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : Invariant.Context (initialState g) x) :
    Invariant.Context s x := old.later (h.later table input)

theorem Seen.environment (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : Invariant.Environment (initialState g) x) :
    Invariant.Environment s x := old.later (h.later table input)

theorem Seen.accessor {i : Option Nat} (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : LiveAccessor (initialState g) i) :
    LiveAccessor s i := (h.later table input).call old

theorem Seen.counter (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) :
    ∃ n m : Nat, Allocation (initialState g) n ∧ s.atN 2 = index m ∧ n ≤ m := by
  obtain ⟨n,a⟩ := (initialOK input).allocation
  obtain ⟨i,eq,le⟩ := (h.kept table input).clock n a.counter
  have nn : 0 ≤ i := Int.le_trans (Int.natCast_nonneg n) le
  exact ⟨n,i.toNat,a,by rw [index,Int.toNat_of_nonneg nn]; exact eq,
    by simpa using Int.toNat_le_toNat le⟩

theorem Seen.object (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (live : IsObj (getObj (initialState g) k)) :
    IsObj (getObj s k) ∧ Keyed (getObj s k) :=
  (h.protectedStores table input).records _ (bound_of_live live)

theorem Seen.oldCell (h : Seen cfg g s) (table : NoSymbols.Tables cfg)
    (input : Invariant.InputOK g) (old : Bound ((initialState g).atN 1) k) :
    Bound (s.atN 1) k :=
  (h.kept table input).environments _ old

theorem Outcome.advances (ok : Invariant.StateOK base) (after : Outcome base x) :
    Invariant.Advances base x := by
  rcases after with div|⟨_,_,rfl,keep⟩
  · exact .inl div
  · exact .inr (keep.later ok)

theorem Reply.advances (ok : Invariant.StateOK base) (after : Reply base x) :
    Invariant.ReplyAdvances base x := by
  rcases after with ⟨_,_,rfl,keep⟩|⟨_,rfl,done⟩
  · exact keep.later ok
  · exact done.advances ok

def Advances (base : T) : Judgment → Prop
  | .javascript _ o | .expr _ _ _ o | .stat _ _ _ o | .prog _ _ _ o =>
      Invariant.Advances base o.val
  | .spec _ _ _ o => Invariant.ReplyAdvances base o.val

theorem Return.advances (ok : Invariant.StateOK base) (after : Return base q) :
    Advances base q := by
  cases q with
  | spec => exact Reply.advances ok after
  | _ => exact Outcome.advances ok after

theorem visit (table : NoSymbols.Tables cfg) (input : Invariant.InputOK g)
    (path : NoSymbols.Visit cfg g q) :
    defined q = true ∧ Invariant.Later (initialState g) (initialState q) ∧
    Advances (initialState g) q := by
  have checked := all_nodes table input path
  exact ⟨checked.1,(Seen.current path).later table input, checked.2.2.advances (initialOK input)⟩

theorem javascript {p : Program} {o : E .t_out}
    (program : Invariant.Source .t_prog p.val)
    (parser : ∀ s b x, (s,b,some x) ∈ cfg.parses → Invariant.Source .t_prog x)
    (run : Execution.Derives cfg (.javascript p o)) :
    Inspection.Certified cfg (.javascript p o) ∧ Outcome initial o.val ∧
    Invariant.Advances initial o.val := by
  have input : Invariant.InputOK (.javascript p o) := ⟨program.clean,program⟩
  have result := closed (NoSymbols.sourceTables parser) input run
  exact ⟨result.1,result.2,Outcome.advances Invariant.initial_state result.2⟩

theorem javascriptEvery {p : Program} {o : E .t_out}
    (program : Invariant.Source .t_prog p.val)
    (parser : ∀ s b x, (s,b,some x) ∈ cfg.parses → Invariant.Source .t_prog x)
    (h : Seen cfg (.javascript p o) s) :
    Invariant.Later initial s ∧ Retains initial s ∧ Protected initial s := by
  have input : Invariant.InputOK (.javascript p o) := ⟨program.clean,program⟩
  have keep : Retains initial s := h.kept (NoSymbols.sourceTables parser) input
  exact ⟨keep.later Invariant.initial_state,keep,keep.good Invariant.initial_state⟩

end JsProof.JSCert.Typed.Reach
