import FlowClassRegExpDenialOperand

/-! Keep explicit receiver, pattern, flags and completion. No brand check
    or observable argument conversion is performed by the assertion itself. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileGuard.GuardFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve)
open RegExpMatch.AccessFlow (checked path path_effect resolves)
open RegExpRecompile (Machine methodId initial runtime Expect)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session
  read_iff beginScript begin_iff start_again models port respects)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
variable {m n t : Machine}

def call (i : ObjectId) (v : V) : Site → Plan Objects.RegExpRecompile.Exit
  | .borrowed .. => Flow.Recompile.invoke port runtime v .undef .undef
  | .bound .. => Flow.Recompile.invoke port runtime (.object i) (.object i) v

theorem call_iff {i v site out} :
    Runs machine (call i v site) m out t ↔ attempt m i v site = some (out,t) := by
  cases site <;> exact (Flow.Recompile.invoke_iff models).trans Objects.RegExpRecompile.compiled_iff.symm

theorem attempt_iff {i v site goal} :
    Runs machine (call i v site) m (Expect.exit i goal) t ↔ Attempt m i v goal t site := by
  refine ⟨fun yes => attempted (call_iff.mp yes),?_⟩
  intro seen
  cases seen <;> apply (Flow.Recompile.invoke_iff models).mpr <;> assumption

theorem call_again (eq : Same m n) {i v site goal} (seen : Attempt m i v goal t site) :
    ∃ u, Runs machine (call i v site) n (goal.exit i) u ∧ Same t u := by
  cases seen with
  | bound hit | borrowed hit =>
    obtain ⟨u,ran,last⟩ := eq.compiled respects hit
    exact ⟨u,(Flow.Recompile.invoke_iff models).mpr ran,last⟩

theorem missing {x v} (operand : Runs machine (value x) m v t) (i name sym) :
    Runs machine (call i v (.borrowed name sym)) t .typeError t :=
  call_iff.mpr (unbranded (operand_iff.mp operand) _ _)

theorem defined {x v i p} (operand : Runs machine (value x) m v t)
    (slot : m.slots i = some p) (present : v ≠ .undef) (name lit) :
    Runs machine (call i v (.bound name lit)) t .typeError t :=
  call_iff.mpr (extra (operand_iff.mp operand) slot present)

end JsProof.Test262.RegExpCompileGuard.GuardFlow
