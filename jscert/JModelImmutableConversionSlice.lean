import JModelImmutableConversionPair

/-!
Obtain every ordered pair, plus the lower and upper failure families.
A failing lower boundary leaves the upper program entirely unreachable.
The upper failure path selects its valid partner using the actual row index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableConversionSlice
open Test262 Test262.BufferConversions Objects Objects.Buffers Objects.Buffers.Lock
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open ImmutableMachine (action ask query)
open ImmutableWindowGate (call suppliedBy hook ConvertPlan Implements)
open ImmutableConversionPair (argument argument_eq Pair pair_iff Painted painted_iff)
open ImmutableConversionRow (resolved)
variable {rows : List Entry} {p q : ConvertPlan Trace} {left right : Window.Hook Trace}
  {s u : Trace} {b t : Buffer} {r : Window.Result}

theorem run_iff (first : Implements p left) (last : Implements q right) :
    Ends (call p q) (b,s) r (t,u) ↔ Window.slice b left right s = some (r,t,u) :=
  (ImmutableWindowGate.trace first last).trans Window.slice_iff.symm

theorem short {x f err} (bad : Rejects x f err) (other : ConvertPlan Trace) :
    Ends (call (argument x .bad) other) (Lock.receiver 32 none,[]) (.error err)
      (Lock.receiver 32 none,f.after .bad []) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,call,effect]
  change effect ((argument x .bad).bind _) _ = _
  rw [Flow.Linear.sequence,argument_eq x .bad, bad.hook]
  rfl

structure Table (rows : List Entry) : Prop where
  defaultCall : Ends (call (suppliedBy Window.omitted) (suppliedBy Window.omitted))
    (Lock.receiver 8 none,([] : Trace)) (.ok ⟨0,8⟩) (Lock.receiver 8 none,[])
  source : ∃ h, Painted h ∧ ∀ le, Move.Painted 0 le 0 (BufferCopy.patternAt 0 8) DataViews.zeros h
  pairs : ∀ e ∈ rows, ∀ d ∈ rows, ∃ a z, Pair e d a z
  lower : ∀ x f err, Rejects x f err → ∀ other : ConvertPlan Trace,
    Ends (call (argument x .bad) other) (Lock.receiver 32 none,[]) (.error err)
      (Lock.receiver 32 none,f.after .bad [])
  upper : ∀ i : Nat, i < 4 → ∃ h : i % rows.length < rows.length,
    ∃ a, Ends (ImmutableConversionRow.resolve .slice (rows[i % rows.length]).row) () a () ∧
      ∀ x f err, Rejects x f err →
        let y := Arg.input .value (.primitive a.raw)
        Ends (call (argument y .good) (argument x .bad)) (Lock.receiver 32 none,[]) (.error err)
          (Lock.receiver 32 none,f.after .bad (Form.value.after .good []))

theorem table_iff : Table rows ↔ Slices rows := by
  constructor
  · intro h
    obtain ⟨src,fill,stores⟩ := h.source
    refine ⟨(run_iff (hook _) (hook _)).mp h.defaultCall,
      ⟨src,painted_iff.mp fill,stores⟩,?_,?_,?_⟩
    · intro e left d right
      obtain ⟨a,z,good⟩ := h.pairs e left d right
      exact ⟨a,z,pair_iff.mp good⟩
    · exact fun x f err bad other => (run_iff (argument_eq x .bad) (hook other)).mp
        (h.lower x f err bad (suppliedBy other))
    · intro i lt
      obtain ⟨bound,a,valid,failed⟩ := h.upper i lt
      exact ⟨bound,a,resolved.mp valid,fun x f err bad =>
        (run_iff (argument_eq _ _) (argument_eq _ _)).mp (failed x f err bad)⟩
  · intro h
    obtain ⟨src,fill,stores⟩ := h.source
    refine ⟨(run_iff (hook _) (hook _)).mpr h.defaults,
      ⟨src,painted_iff.mpr fill,stores⟩,?_,fun _ _ _ bad => short bad,?_⟩
    · intro e left d right
      obtain ⟨a,z,good⟩ := h.pairs e left d right
      exact ⟨a,z,pair_iff.mpr good⟩
    · intro i lt
      obtain ⟨bound,a,valid,failed⟩ := h.upper i lt
      exact ⟨bound,a,resolved.mpr valid,fun x f err bad =>
        (run_iff (argument_eq _ _) (argument_eq _ _)).mpr (failed x f err bad)⟩

end JsProof.JSCert.Registered.ImmutableConversionSlice
