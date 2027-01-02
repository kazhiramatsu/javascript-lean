import FlowGlobalTopRun

/-!
An accepted file fixes the source, mode and final projected heap.
Expose the strict execution restriction separately from syntax and
the old observed facts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

open GlobalTop (lex parse approved required)
variable {src : String}

def Observed (mode : Option Bool) (strict : Bool) (p : Script) :=
  required mode strict ∧ mode = profile p ∧ Trace (run strict p) blank () (last p)

theorem evaluated (selected : required mode strict) (ok : approved mode p = true) :
    Observed mode strict p :=
  ⟨selected,run_iff.mpr ⟨ok,rfl⟩⟩

theorem observed_iff : Observed mode strict p ↔ GlobalTop.Observed mode strict p :=
  ⟨fun a => GlobalTop.evaluated a.1 (run_iff.mp a.2).1,fun a => evaluated a.2.1 a.1⟩

def Pass (mode : Option Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode strict p

theorem pass_iff : Pass mode strict src ↔ GlobalTop.Pass mode strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => observed_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (selected : required mode strict) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated selected ok⟩

theorem Pass.replay (ok : Pass mode strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧
    approved mode p = true ∧ required mode strict :=
  (pass_iff.mp ok).replay

theorem Pass.trace (ok : Pass mode strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      required mode strict ∧ mode = profile p ∧ Trace (run strict p) blank () (last p) :=
  ok

end JsProof.Test262.GlobalTopComposition
