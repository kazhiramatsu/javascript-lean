import Test262HarnessConstructRead

/-!
The isConstructor helper is a normal function declaration in the required harness. Its strict type check precedes every use of Reflect.construct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessConstruct
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def check : Assertion → Bool
  | .throws x _ => !HarnessSelf.callable x.value
  | .returns f b => decide (GlobalConstructor.helper (capability f) = some b)

inductive Applied : Assertion → Prop where
  | guarded (invalid : HarnessSelf.callable x.value = false)
      (caught : ∀ strict, Caught strict label) : Applied (.throws x label)
  | returned (answer : Tested f b) : Applied (.returns f b)

theorem check_iff {a} : check a = true ↔ Applied a := by
  constructor
  · cases a with
    | throws x label => exact fun _ => .guarded (not_callable x) (fun s => throws_early s label)
    | returns f b =>
      rw [check,decide_eq_true_eq]
      exact fun ok => .returned (helper_iff.mp ok)
  · intro ok
    cases ok with
    | guarded no => rw [check,no];rfl
    | returned yes => rw [check,decide_eq_true_eq];exact helper_iff.mpr yes

inductive Trace : Program → Prop where
  | done : Trace []
  | next (step : Applied x) (tail : Trace xs) : Trace (x::xs)

theorem trace_iff : List.all p check = true ↔ Trace p := by
  constructor
  · induction p with
    | nil => exact fun _ => .done
    | cons a ps ih =>
      rw [List.all_cons,Bool.and_eq_true,check_iff]
      exact fun ok => .next ok.1 (ih ok.2)
  · intro ok;induction ok with
    | done => rfl
    | next step _ rest => rw [List.all_cons,check_iff.mpr step,rest];rfl

def approved (p : Program) := decide (p.isEmpty = false) && p.all check

def Runs (p : Program) := p.isEmpty = false ∧ Trace p ∧
  Get GlobalConstructor.noCalls base 3 (key "prototype") (.object 3) 2 (.normal (.object 2),base) ∧
  Get GlobalConstructor.noCalls base 2 (key "map") (.object 2) 2 (.normal (.object 4),base)

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,trace_iff]
  exact ⟨fun ok => ⟨ok.1,ok.2,map_path⟩,fun ok => ⟨ok.1,ok.2.1⟩⟩
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.HarnessConstruct
