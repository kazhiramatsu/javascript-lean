import Test262DataViewResizeRead
import Test262DataViewResizeLoop

/-! Every combination of availability across the three resize attempts
must succeed. The checked trace is unique for a fixed schedule. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews

def both (f : Bool → Bool) := f false && f true

theorem both_iff {f : Bool → Bool} : both f = true ↔ ∀ b, f b = true := by
  rw [both,Bool.and_eq_true]
  exact ⟨(fun h b => by cases b;exact h.1;exact h.2),fun h => ⟨h false,h true⟩⟩

def check (p : Program) : Bool :=
  p.valid && (decide (p.tag = Assignments.ascii "function") &&
    both fun a => both fun b => both fun c => (run p ⟨a,b,c⟩).isSome)

structure Verified (p : Program) : Prop where
  allowed : p.valid = true
  resize : Constructors.Binds (Properties.standard "ArrayBuffer")
    ["ArrayBuffer","prototype","resize"] resizeEntry
  function : p.tag = Assignments.ascii "function"
  ready : p.setup.slot.size viewId (.live p.setup.block.size) =
    some (p.setup.count.getD (p.setup.initial - p.setup.offset))
  all : ∀ r, ∃ t, Passed p r t

variable {p : Program}

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,both_iff]
  constructor
  · rintro ⟨ok,tag,every⟩
    refine ⟨ok,resize_intrinsic.1,tag,(starts (valid_iff.mp ok).1).2.2,?_⟩
    rintro ⟨a,b,c⟩
    have yes := both_iff.mp (both_iff.mp (every a) b) c
    cases trace : run p ⟨a,b,c⟩ with
    | none => rw [trace] at yes;cases yes
    | some t => exact ⟨t,(run_iff ok).mp trace⟩
  · intro verified
    refine ⟨verified.allowed,verified.function,?_⟩
    intro a
    refine both_iff.mpr (fun b => both_iff.mpr (fun c => ?_))
    obtain ⟨t,pass⟩ := verified.all ⟨a,b,c⟩
    rw [(run_iff verified.allowed).mpr pass];rfl

theorem Verified.each (ok : Verified p) (r : Schedule) :
    ∃ t, Passed p r t ∧ ∀ u, Passed p r u → u = t := by
  obtain ⟨t,pass⟩ := ok.all r
  exact ⟨t,pass,fun _ other => Passed.unique ok.allowed other pass⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.DataViewResize
