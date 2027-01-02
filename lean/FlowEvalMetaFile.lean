import FlowEvalMetaPair
import Test262EvalMeta

/-!
All four wrapper shapes expose a composable heap program. Two invalid
attempts run on successive heaps. Positive pairs execute the source
observations and preserve the original grammar and literal checks.
Both directions retain the original caller mode and full source binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}
open EvalMeta (Attempt Handler fault delivered reset Blocked)
variable {a other : Attempt}
open EvalMeta (methodSite afterCall allocated parent another retarget)
variable {n expected : Nat}


open EvalMeta (parse lex check)
variable {p : EvalMeta.Program} {src : String}

def program (caller : Bool) : EvalMeta.Program → Code Heap Unit
  | .rejects a => reject caller a
  | .twice a b => twice caller a b
  | .construct s => targetPair caller s
  | .prototype s n expected => superPair caller s n expected

def Effects (caller : Bool) (p : EvalMeta.Program) := ∃ t, Trace (program caller p) initial () t

theorem effects_iff : Effects caller p ↔ EvalMeta.Effects caller p := by
  cases p with
  | rejects a =>
    constructor
    · rintro ⟨h,ran⟩
      have hit := reject_iff.mp ran
      exact ⟨h,hit,(hit.early caller).2.1⟩
    · rintro ⟨h,w,_⟩
      exact ⟨h,reject_iff.mpr w⟩
  | twice a b =>
    constructor
    · rintro ⟨t,ran⟩
      obtain ⟨h,first,second,different⟩ := twice_iff.mp ran
      exact ⟨h,t,first,second,(first.early caller).2.1,(second.early caller).2.1,different⟩
    · rintro ⟨h,t,first,second,_,_,different⟩
      exact ⟨t,twice_iff.mpr ⟨h,first,second,different⟩⟩
  | construct text =>
    constructor
    · rintro ⟨t,ran⟩
      have parsed := (target_iff.mp ran).1
      obtain ⟨first,second,rest⟩ := target_steps parsed caller
      exact ⟨parsed,(ordinaryCall_eq ..).symm.trans (trace_iff.mp first),
        (construct_eq ..).symm.trans (trace_iff.mp second),rest⟩
    · exact fun w => ⟨_,target_ready w.1 caller⟩
  | prototype text n expected =>
    constructor
    · rintro ⟨t,ran⟩
      obtain ⟨parsed,rfl,_⟩ := super_iff.mp ran
      obtain ⟨first,change,second,rest⟩ := super_steps parsed caller n
      exact ⟨parsed,rfl,(methodCall_eq ..).symm.trans (store_trace.mp first),
        Objects.Prototypes.set_sound (reparent_iff.mp change),
        (methodCall_eq ..).symm.trans (store_trace.mp second),rest⟩
    · rintro ⟨parsed,rfl,_⟩
      exact ⟨_,super_ready parsed caller n⟩

theorem check_iff (caller : Bool) (p : EvalMeta.Program) : check p = true ↔ Effects caller p :=
  (EvalMeta.check_iff caller p).trans effects_iff.symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_iff : Pass caller src ↔ EvalMeta.Pass caller src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl effects_iff)

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true :=
  EvalMeta.replay (pass_iff.mp ok)

theorem effects (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ EvalMeta.Read.script ts = some (p,[]) ∧
      ∀ mode, ∃ t, Trace (program mode p) initial () t := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,EvalMeta.parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.EvalMetaComposition
