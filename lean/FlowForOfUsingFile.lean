import FlowForOfUsingHelper
import Test262ForOfUsing

/-!
Draft ECMA-262 (23 December 2026). Distinguish unprefixed strict
modules from ordinary and async Scripts. TDZ rejection in an async
Script needs a handled completion and a single empty host report.
The module instead awaits each disposer before continuing the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfUsingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Table)
open ForOf.Using (Hint Record AwaitState Visit value record method success)
variable {k : Hint} {env : Environment} {s t : Memory} {x n : Nat}
  {f : Closure} {stack rest : List Record} {jobs : List (Async.Job Nat)}

open ForOf.Using (Goal parse check initial flat returns)
abbrev Script := ForOf.Using.Program

def Verified (g : Goal) : Script → Prop
  | .tdz => g ≠ .asyncModule ∧
    (∀ h old, Trace (headRead old) h (.referenceError,[]) h) ∧
    (g = .asyncScript → ∀ h old, Reported h old)
  | .capture xs ys => g ≠ .asyncScript ∧ Captured g.kind xs ys

theorem verified_iff (g p) : Verified g p ↔ ForOf.Using.Verified g p := by
  cases p with
  | tdz =>
    constructor
    · rintro ⟨mode,head,finished⟩
      exact ⟨mode,fun h old => headRead_iff.mp (head h old),
        fun async h old => reported_iff.mp (finished async h old)⟩
    · rintro ⟨mode,head,finished⟩
      exact ⟨mode,fun h old => headRead_iff.mpr (head h old),
        fun async h old => reported_iff.mpr (finished async h old)⟩
  | capture xs ys => rw [Verified,ForOf.Using.Verified,captured_iff]

theorem check_iff (g p) : check g p = true ↔ Verified g p :=
  (ForOf.Using.check_iff g p).trans (verified_iff g p).symm

def Pass (g : Goal) (strict : Bool) (source : String) : Prop :=
  (g = .asyncModule → strict = false) ∧
  ∃ header body ts p,
    source = script strict (header ++ body) ∧ headerOK header = true ∧
    AsyncFromSync.lexAll body = .ok ts ∧ Runtime.Lex.Scanned false false (bytes body) ts ∧
    parse g ts = some p ∧ Verified g p

def ModulePass (source : String) : Prop := Pass .asyncModule false source

theorem pass_iff {g strict source} :
    Pass g strict source ↔ ForOf.Using.Pass g strict source := by
  constructor
  · rintro ⟨mode,a,b,t,p,e,h,l,s,u,v⟩
    exact ⟨mode,a,b,t,p,e,h,l,s,u,(verified_iff ..).mp v⟩
  · rintro ⟨mode,a,b,t,p,e,h,l,s,u,v⟩
    exact ⟨mode,a,b,t,p,e,h,l,s,u,(verified_iff ..).mpr v⟩

theorem module_iff {source} : ModulePass source ↔ ForOf.Using.ModulePass source := pass_iff

theorem pass_both {g} {raw header body : String} {ts p}
    (ordinary : g ≠ .asyncModule)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncFromSync.lexAll body = .ok ts) (parsed : parse g ts = some p)
    (ok : check g p = true) (strict : Bool) : Pass g strict (script strict raw) :=
  ⟨fun impossible => False.elim (ordinary impossible),header,body,ts,p,
    congrArg (script strict) bind,comment,tokens,AsyncFromSync.scanned tokens,
    parsed,(check_iff ..).mp ok⟩

theorem pass_module {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncFromSync.lexAll body = .ok ts) (parsed : parse .asyncModule ts = some p)
    (ok : check .asyncModule p = true) : ModulePass raw :=
  ⟨fun _ => rfl,header,body,ts,p,bind,comment,tokens,
    AsyncFromSync.scanned tokens,parsed,(check_iff ..).mp ok⟩

theorem replay {g strict source} (ok : Pass g strict source) :
    ∃ ts p, LexedWith AsyncFromSync.lexAll strict source ts ∧ parse g ts = some p ∧
      check g p = true := ForOf.Using.replay (pass_iff.mp ok)

theorem covered {strict source} (ok : Pass .asyncScript strict source) :
    ∃ ts, LexedWith AsyncFromSync.lexAll strict source ts ∧
      parse .asyncScript ts = some .tdz ∧
      ∀ h old, Trace (headRead old) h (.referenceError,[]) h ∧ Reported h old := by
  obtain ⟨ts,lexed,parsed,both⟩ := ForOf.Using.covered (pass_iff.mp ok)
  exact ⟨ts,lexed,parsed,fun h old =>
    ⟨headRead_iff.mpr (both h old).1,reported_iff.mpr (both h old).2⟩⟩

theorem after_await {source} (ok : ModulePass source) :
    ∃ ts xs h table fs seen, LexedWith AsyncFromSync.lexAll false source ts ∧
      parse .asyncModule ts = some (.capture xs xs) ∧
      Indexed .async [] initial 0 [] xs h table fs seen ∧ returns seen = xs ∧
      (flat seen).length = 3 ∧ fs.length = 3 ∧
      Trace (invoke h table 0 3) () (ForOf.Lexical.answers (xs.map value)) () := by
  obtain ⟨ts,xs,h,fs,seen,lexed,parsed,ran,observed,awaited,size,saved⟩ :=
    ForOf.Using.after_await (module_iff.mp ok)
  refine ⟨ts,xs,h,_,fs,seen,lexed,parsed,indexed_iff.mpr ⟨iterations_iff.mpr ran,rfl⟩,
    observed,awaited,size,?_⟩
  rw [Trace,Query.trace,invoke_eq,saved]

end JsProof.Test262.ForOfUsingComposition
