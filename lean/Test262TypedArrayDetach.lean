import Test262TypedArrayDetachProbe

/-! For every configuration of the pinned constructor helper, execute
the outer factory loop and the inner constructor loop. Check a maximal
set of element kinds once. Program evaluation needs no heap or table
unrolling per factory because the derivation reconstructs them. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDetach
open Objects.TypedArrays TypedArrayFamily TypedArrayStates TypedArraySetup

structure Iteration (p : Program) (f : Factory) (kind : Element) : Prop where
  allowed : p.request.ok kind = true
  before : Built p.request kind f
  host : Detached (p.request.layout kind f) (p.request.capacity kind)
  after : Passes (p.request.layout kind f) p.probe

inductive Loops (p : Program) (kinds : List Element) : List Factory → Prop where
  | nil : Loops p kinds []
  | next : Visits (Iteration p f) kinds → Loops p kinds rest → Loops p kinds (f :: rest)

theorem loops_iff {p : Program} {kinds : List Element} {fs : List Factory} :
    Loops p kinds fs ↔ ∀ f ∈ fs, Visits (Iteration p f) kinds := by
  constructor
  · intro run
    induction run with
    | nil => intro f impossible;cases impossible
    | next here _ ih =>
      intro f inside
      cases inside with
      | head => exact here
      | tail _ later => exact ih f later
  · intro every
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      exact .next (every f (.head _)) (ih fun g inside => every g (.tail _ inside))

def Verified (p : Program) : Prop :=
  ∀ (flags : Features) (float16 : Bool),
    factories p.request.selection flags ≠ [] ∧ p.family.elements float16 ≠ [] ∧
    Loops p (p.family.elements float16) (factories p.request.selection flags)

def check (p : Program) : Bool :=
  (p.family.elements true).all (fun k => p.request.ok k && checkProbe k p.probe)

theorem verified_iff {p : Program} : check p = true ↔ Verified p := by
  rw [check,Values.checked_all]
  constructor
  · intro checked flags enabled
    refine ⟨TypedArraySetup.nonempty _ _,p.family.nonempty _,loops_iff.mpr ?_⟩
    intro f inside
    apply visits_iff.mpr
    intro k mem
    have seen := ((p.family.admitted k enabled).mp mem).1
    have both := checked k ((p.family.admitted k true).mpr ⟨seen,.inl rfl⟩)
    obtain ⟨ok,probe⟩ := (Bool.and_eq_true _ _).mp both
    have ready := built ok inside
    exact ⟨ok,ready,detach _ _,(probe_iff ready.alignment).mp probe⟩
  · intro verified k mem
    obtain ⟨someFactory,_,loops⟩ := verified ⟨false,false,false⟩ true
    cases fs : factories p.request.selection ⟨false,false,false⟩ with
    | nil => exact False.elim (someFactory fs)
    | cons f rest =>
      have inside : f ∈ factories p.request.selection ⟨false,false,false⟩ := by
        rw [fs];exact .head _
      have run := visits_iff.mp (loops_iff.mp loops f inside) k mem
      exact (Bool.and_eq_true _ _).mpr ⟨run.allowed,(probe_iff run.before.alignment).mpr run.after⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.TypedArrayDetach
