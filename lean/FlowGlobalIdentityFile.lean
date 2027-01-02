import FlowGlobalIdentityRun

/-!
Retain the full script, strict-mode admission and observable result.
A restore witness includes both the VM run and the original projection
of its saved, temporary and restored states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

open GlobalIdentity (lex parse approved)
variable {source : String}

structure Runs (onlyStrict strict : Bool) (p : Script) : Prop where
  flags : p.strictOnly = onlyStrict
  enabled : onlyStrict = true → strict = true
  execution : Executed strict p p.result

theorem runs_iff : Runs onlyStrict strict p ↔ GlobalIdentity.Runs onlyStrict strict p :=
  ⟨fun ok => ⟨ok.flags,ok.enabled,run_iff.mp ok.execution⟩,
   fun ok => ⟨ok.flags,ok.enabled,run_iff.mpr ok.execution⟩⟩

theorem approved_iff (enabled : onlyStrict = true → strict = true) :
    approved onlyStrict p = true ↔ Runs onlyStrict strict p :=
  (GlobalIdentity.approved_iff enabled).trans runs_iff.symm

def Pass (onlyStrict strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs onlyStrict strict p

theorem pass_iff : Pass onlyStrict strict source ↔ GlobalIdentity.Pass onlyStrict strict source :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => runs_iff

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved onlyStrict p = true) (strict : Bool)
    (enabled : onlyStrict = true → strict = true) :
    Pass onlyStrict strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(approved_iff enabled).mp ok⟩

theorem Pass.replay (ok : Pass onlyStrict strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      (onlyStrict = true → strict = true) ∧ approved onlyStrict p = true :=
  (pass_iff.mp ok).replay

theorem Pass.restore {which : Intrinsic} {n : Nat} (ok : Pass onlyStrict strict source)
    (original : ∀ ts, LexedWith lex strict source ts → parse ts = some (.save which n))
    (id : ObjectId) (call : Hook) :
    ∃ t, Trace (save call strict which (num n)) (setup which id) (.normal (num n)) t ∧
      Restored (setup which id) 0 (varKey which.name) (varKey which.copy) (.object id) (num n) t := by
  obtain ⟨ts,p,spell,read,ran⟩ := ok
  cases Option.some.inj (read.symm.trans (original ts spell))
  obtain ⟨t,trace⟩ := ran.execution call (fun _ => 0) id
  exact ⟨t,trace,(save_iff.mp trace).2⟩

end JsProof.Test262.GlobalIdentityComposition
