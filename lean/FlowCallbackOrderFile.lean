import FlowCallbackOrderRun

/-!
The existing parser and postconditions are unchanged. Strictness affects
each comparator activation and cannot affect the output order or the
rendered strings. The VM leaves the post-stringification heap available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

open CallbackOrder (lex parse check)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧ Trace (run p) base () t

theorem pass_iff {strict src} : Pass strict src ↔ CallbackOrder.Pass strict src := by
  constructor
  · rintro ⟨ts,p,t,read,parsed,ok⟩
    exact ⟨ts,p,read,parsed,observed_iff.mp ⟨t,ok⟩⟩
  · rintro ⟨ts,p,read,parsed,observed⟩
    obtain ⟨t,ok⟩ := observed_iff.mpr observed
    exact ⟨ts,p,t,read,parsed,ok⟩

theorem check_iff : check p = true ↔ ∃ t, Trace (run p) base () t :=
  CallbackOrder.check_iff.trans observed_iff.symm

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨t,ran⟩ := check_iff.mp ok
  exact ⟨ts,p,t,lexedWith lex bind comment tokens strict,parsed,ran⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  CallbackOrder.replay (pass_iff.mp ok)

theorem Pass.trace {strict src} (ok : Pass strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ CallbackOrder.Read.script ts = some (p,[]) ∧
      Trace (run p) base () t ∧
      ∃ xs ys, ArraySort.decorate descending 0 (elements p.input) = some xs ∧
        ArraySort.Stable xs ys ∧ ys.map ArraySort.Entry.value = elements p.expected ∧
        ∀ pairs, Admitted xs pairs → ∀ start : Realm,
          ∃ signs, Trace (schedule strict pairs) start signs start ∧
            Correct pairs signs ∧ signs.length = pairs.length := by
  obtain ⟨ts,p,t,read,parsed,ran⟩ := ok
  exact ⟨ts,p,t,read,CallbackOrder.parse_iff.mp parsed,ran,stable ran strict⟩

end JsProof.Test262.CallbackOrderComposition
