import FlowLexicalDynamicRun
import Test262LexicalDynamic

/-!
Keep the mode selected by the whole outer Script, including its parsed
inner text. Direct and declaration-only forms require sloppy mode.
Only the strict profile admits an actual generated-function call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}
open LexicalDynamic (Generated callable)
open ReturnFlowComposition (invoke invoke_eq)
variable {fn : Generated} {answer : Except V V}
open LexicalDynamic (Mode Observation family required allowed)
variable {p : LexicalDynamic.Program} {r : Observation} {mode : Mode}


open AsyncFromSync (lexAll)
open LexicalDynamic (read check)
variable {strict : Bool} {source : String}

theorem checkAt_iff : LexicalDynamic.checkAt strict p = true ↔
    (allowed (family p) strict = true → Accepted strict p) :=
  LexicalDynamic.checkAt_iff.trans (imp_congr Iff.rfl accepted_iff.symm)

theorem check_iff : check p = true ↔ Observed p := LexicalDynamic.check_iff.trans observed_iff.symm

def Pass (mode : Mode) (strict : Bool) (source : String) :=
  allowed mode strict = true ∧
  ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧ Accepted strict p

theorem pass_iff : Pass mode strict source ↔ LexicalDynamic.Pass mode strict source :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl accepted_iff))

theorem pass {mode strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) (allow : allowed mode strict = true) :
    Pass mode strict (script strict raw) := by
  refine ⟨allow,ts,p,lexedWith lexAll bind comment tokens strict,parsed,?_⟩
  apply check_iff.mp ok
  rw [(LexicalDynamic.read_iff.mp parsed).2]
  exact allow

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok (by cases strict <;> rfl)

theorem replay (h : Pass mode strict source) :
    allowed mode strict = true ∧
    ∃ ts p, LexedWith lexAll strict source ts ∧ read mode ts = some p ∧
      check p = true ∧ Accepted strict p := by
  obtain ⟨ok,ts,p,lexed,parsed,ran⟩ := h
  exact ⟨ok,ts,p,lexed,parsed,check_iff.mpr (all_modes p),ran⟩

theorem no_strict_direct (src : String) : ¬Pass .direct true src :=
  fun h => Bool.false_ne_true h.1

theorem no_strict_names (src : String) : ¬Pass .names true src :=
  fun h => Bool.false_ne_true h.1

theorem no_sloppy_call (src : String) : ¬Pass .strict false src :=
  fun h => Bool.false_ne_true h.1

end JsProof.Test262.LexicalDynamicComposition
