import Test262ComputedOrderParse
import Test262ComputedOrderObserve
import Test262Source

/-!
Source-bound replay for both script modes. Every descriptor installation occurs before the ordered observation chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

def execute (p : Program) : Option Classes.Store := do
  let (f,h) ← begin p.site
  let h ← build p.env f h p.items
  validate p.env f h p.probes

def check (p : Program) := (execute p).isSome

def Effects (p : Program) :=
  ∃ f start keys ready finish, begin p.site = some (f,start) ∧
    Installed p.env f start p.items keys ready ∧ Observed p.env f ready p.probes finish

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    unfold check execute at ok
    cases init : begin p.site with
    | none => rw [init] at ok; cases ok
    | some pair =>
      obtain ⟨f,h⟩ := pair
      simp only [init,Option.bind_eq_bind,Option.bind_some] at ok
      cases made : build p.env f h p.items with
      | none => rw [made] at ok; cases ok
      | some ready =>
        simp only [made,Option.bind_some] at ok
        cases observed : validate p.env f ready p.probes with
        | none => rw [observed] at ok; cases ok
        | some finish =>
          obtain ⟨keys,install⟩ := build_order made
          exact ⟨f,h,keys,ready,finish,init,install,validate_all observed⟩
  · rintro ⟨f,h,keys,ready,finish,init,install,observed⟩
    simp only [check,execute,init,Option.bind_eq_bind,Option.bind_some,
      install.replay,observed.replay,Option.isSome_some]

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.ComputedOrder
