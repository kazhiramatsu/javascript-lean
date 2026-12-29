import Test262ScalarArgumentRead

/-!
Whole-file proof with an explicit host boundary. The only state-changing dynamic sites are literal eval of var x and the empty Function constructor. The final state is invariant under any permission sufficient for all sites.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)

inductive Installed (strict : Bool) : Setup → Prop where
  | empty : Installed strict .empty
  | hoist : plain.declare (.script strict) xkey .variable = some (declare xkey .undef) →
      (env .hoist).own xkey = some (.data .undef true true false) → Installed strict .hoist
  | symbol : plain.declare (.script strict) skey .variable = some (declare skey .undef) →
      (declare skey .undef).assign (.script strict) skey sym = some (declare skey sym) →
      (∀ w : Symbols.Constant, w.id ≠ Symbols.firstFree) → Installed strict .symbol

theorem installed (strict : Bool) (decl : Setup) : Installed strict decl := by
  cases decl with
  | empty => exact .empty
  | hoist => exact .hoist (hoist strict).1 (hoist strict).2.2
  | symbol =>
    have ok := symbol_binding strict
    exact .symbol ok.1 ok.2.1 ok.2.2.2

theorem Trace.permitted (done : Trace allow strict s qs t)
    (permit : qs.any (fun q => q.arg.compiles) = true → host = true) :
    Trace host strict s qs t := by
  induction done with
  | nil => exact .nil
  | @cons s q _ qs _ first _ ih =>
    rw [List.any_cons,Bool.or_eq_true] at permit
    refine .cons ⟨?_,first.2⟩ (ih (fun need => permit (.inr need)))
    rw [granted,Bool.or_eq_true]
    cases test : q.arg.compiles with
    | true => exact .inr (permit (.inl test))
    | false => exact .inl rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Installed strict p.setup ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,installed _ _,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,_,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.execution (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Installed strict p.setup ∧
      ∃ t, ∀ host, (p.compiles = true → host = true) ↔
        Trace host strict (initial p.setup) p.checks t := by
  obtain ⟨ts,p,spell,read,decl,run⟩ := ok
  obtain ⟨t,done⟩ := run strict
  exact ⟨ts,p,spell,read,decl,t,fun _ => ⟨done.permitted,fun trace => trace.requires⟩⟩

def Predicate.exact (k : Predicate) : V → Prop
  | .object _ | .symbol _ => False
  | .primitive d =>
    match k with
    | .finite => ∃ p q, NumberOps.Ratio d p q
    | .integer => ∃ z, NumberOps.Exact d z
    | .nan => d = .number .nan
    | .safe => ∃ z, NumberOps.Exact d z ∧ z.natAbs ≤ 2^53 - 1

theorem Predicate.exact_iff (k : Predicate) (x : V) :
    Returned x (.number k) (.flag true) ↔ k.exact x := by
  rw [returned_iff,serve,Datum.flag.injEq]
  cases x with
  | object | symbol => exact ⟨fun eq => (by cases eq),fun impossible => False.elim impossible⟩
  | primitive d =>
    cases k with
    | finite => exact NumberOps.isFinite_ratio d
    | integer => exact NumberOps.isInteger_iff d
    | nan => exact NumberOps.isNaN_iff d
    | safe => exact NumberOps.isSafeInteger_iff d

theorem Step.frame {s t : State} (done : Step strict s a v t)
    (fixed : strict = true ∨ s.scope ≠ .empty) : t.scope = s.scope := by
  cases done with
  | script empty _ =>
    cases fixed with
    | inl yes => exact (show post strict = .empty from by rw [yes];rfl).trans empty.symm
    | inr bound => exact False.elim (bound empty)
  | _ => rfl

theorem Trace.frame (done : Trace allow strict s qs t)
    (fixed : strict = true ∨ s.scope ≠ .empty) : t.scope = s.scope := by
  induction done with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_,_,one,_⟩ := head
    have eq := one.frame fixed
    exact (ih (by rw [eq];exact fixed)).trans eq

end JsProof.Test262.ScalarArgument
