import FlowWithScopeReferenceLifetime

/-!
The with statement is restricted to sloppy scripts. Certification binds the
actual source to the machine produced by hoisting, retains the complete
final world, and requires a with entry and a final observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

def setup (p : WithScope.Program) : Task := hoisted (enterStmt [] {} p.code) p.code.functions
def reserved (p : WithScope.Program) : World := {global := Cells.reserve [] p.code.vars}

def Initial (p : WithScope.Program) (m : Machine) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (setup p) (reserved p))
    (Flow.VM.start (.done (m.stack,m.control)) m.state)

theorem initial_iff {p : WithScope.Program} : Initial p m ↔ p.initial = some m := by
  rw [Initial,trace_iff,setup,hoisted_eq,WithScope.Program.initial]
  unfold reserved
  cases hoist {global := Cells.reserve [] p.code.vars} p.code.functions <;> rfl

def Effects (p : WithScope.Program) (s : World) :=
  ∃ m, Initial p m ∧ Trace m (terminal s)

theorem effects_iff {p : WithScope.Program} :
    Effects p s ↔ ∃ m, p.initial = some m ∧ Ran m s :=
  exists_congr fun _ => and_congr initial_iff trace_iff_ran

theorem completed {p : WithScope.Program} {d : Nat} (ok : p.run d = some s) :
    ∃ m, Initial p m ∧ Flow.Conditions.check interpreter.machine (d+1)
      (Flow.SmallStep.start Machine) (fun _ n => n = terminal s) m := by
  obtain ⟨m,h,ran⟩ := GeneratorMeta.unpack ok
  exact ⟨m,initial_iff.mpr h,budget.mpr ran⟩

def Checked (p : WithScope.Program) :=
  p.code.endsCheck = true ∧ ∃ s, Effects p s ∧ s.trace.any Event.entered = true ∧
    s.trace.any Event.observed = true

theorem checked_iff {p : WithScope.Program} : Checked p ↔ p.Success := by
  constructor
  · rintro ⟨endCheck,s,trace,events⟩
    obtain ⟨m,h,done⟩ := effects_iff.mp trace
    exact ⟨endCheck,m,s,h,done,events⟩
  · rintro ⟨endCheck,m,s,h,done,events⟩
    exact ⟨endCheck,s,effects_iff.mpr ⟨m,h,done⟩,events⟩

theorem check_iff {p : WithScope.Program} : Checked p ↔ ∃ n, p.checkAt n = true :=
  checked_iff.trans WithScope.check_iff

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {src : String} : Pass strict src ↔ WithScope.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => checked_iff

theorem pass {src header body : String} {ts : Tokens} {p : WithScope.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (evaluated : p.check = true) : Pass false (script false src) :=
  pass_iff.mpr (WithScope.pass bind comment lex read evaluated)

theorem no_strict {src : String} : ¬Pass true src :=
  fun ok => WithScope.no_strict (pass_iff.mp ok)

theorem replay {src : String} (h : Pass false src) :
    ∃ ts p m s, LexedWith lexAll false src ts ∧ parse ts = some p ∧ Initial p m ∧
      Trace m (terminal s) ∧ s.trace.any Event.entered = true ∧ s.trace.any Event.observed = true := by
  obtain ⟨_,ts,p,l,r,_,s,⟨m,init,done⟩,events⟩ := h
  exact ⟨ts,p,m,s,l,r,init,done,events⟩

end JsProof.Test262.WithScopeComposition
