import Test262WordTableState
import Test262StaticArrowRun

/-!
A nonempty sequence of global variable declarations. Every initializer
writes the same exact one. No statement calls the assert binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WordTable
open JsProof.Objects
open Directive (key number)
open TopLevel (varProperty)
open JsProof.Test262.Runtime (Tokens)
open Negative.Names (Permitted)

def seed (assertion : Objects.Value) :=
  ({} : Object).put (key "assert") (varProperty assertion)

theorem common (assertion : Objects.Value) (xs : List String) : Suitable (seed assertion) xs := by
  refine ⟨rfl,?_⟩
  intro x _
  by_cases eq : key x = key "assert"
  · exact .inr ⟨assertion,by rw [eq];exact Object.own_put ..⟩
  · exact .inl ((Object.own_put_other {} eq _).trans rfl)

def Evaluated (xs : List String) (initial : Object) :=
  ∃ declared final, Declared initial xs declared ∧ Preserves initial declared ∧
    Assigned (number 1) declared xs final ∧ Known final xs (number 1)

theorem effect {xs : List String} {g : Object} (ok : Suitable g xs) : Evaluated xs g := by
  obtain ⟨t,declared,available,kept⟩ := entered ok
  obtain ⟨u,executed,done,_⟩ := initialized (number 1) available
  exact ⟨t,u,declared,kept,executed,done⟩

theorem replaced (assertion : Objects.Value) {xs : List String}
    (has : "assert" ∈ xs) :
    ∃ t u, Declared (seed assertion) xs t ∧
      t.own (key "assert") = some (varProperty assertion) ∧
      Assigned (number 1) t xs u ∧
      u.own (key "assert") = some (varProperty (number 1)) := by
  obtain ⟨t,u,a,kept,b,wrote⟩ := effect (common assertion xs)
  exact ⟨t,u,a,kept _ _ (Object.own_put ..),b,wrote _ has⟩

def lex (s : String) : JsProof.Result Tokens :=
  match Runtime.tokenize false s with
  | some ts => .ok ts
  | none => JsProof.reject "var" "unsupported variable list"

theorem scanned {s ts} (ok : lex s = .ok ts) :
    Runtime.Lex.Scanned true true (Negative.bytes s) ts := by
  unfold lex at ok
  cases scan : Runtime.tokenize false s with
  | none => rw [scan] at ok;cases ok
  | some _ => rw [scan] at ok;cases ok;exact Runtime.tokenize_sound scan

abbrev Program := List String
def parse : Tokens → Option Program
  | [] => some []
  | ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::⟨.number 1,_⟩::⟨.semi,_⟩::t => do
    return x :: (← parse t)
  | _ => none

def available (x : String) :=
  x == "assert" || x == "valueOf" || x == "toString" || Realm.available x

def valid : List String → Bool
  | [] => true
  | x::xs => available x && LanguageWords.allowed true ⟨x,false⟩ && valid xs

def approved (p : Program) := !p.isEmpty && valid p


theorem valid_append {p q : Program} (left : valid p = true) (right : valid q = true) :
    valid (p ++ q) = true := by
  induction p with
  | nil => exact right
  | cons x xs ih =>
    rw [valid,Bool.and_eq_true] at left
    rw [List.cons_append,valid,left.1,ih left.2]
    rfl

structure Entries where
  names : Program
  check : approved names = true

def Entries.merge (l r : Entries) : Entries := by
  refine ⟨l.names ++ r.names,?_⟩
  have left := l.check
  have right := r.check
  rw [approved,Bool.and_eq_true] at left right ⊢
  refine ⟨?_,valid_append left.2 right.2⟩
  have present := left.1
  cases eq : l.names with
  | nil => rw [eq] at present;cases present
  | cons => rfl

theorem checked {xs : List String} (ok : valid xs = true) (mode : Bool) :
    ∀ x ∈ xs, available x = true ∧ Permitted mode (LanguageWords.Spelling.asRole ⟨x,false⟩ .binding) := by
  induction xs with
  | nil => intro x h;cases h
  | cons x xs ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
    intro y m
    cases m with
    | head =>
      have accepted := LanguageWords.accepted_iff.mp ok.1.2
      cases mode
      · exact ⟨ok.1.1,accepted.sloppy⟩
      · exact ⟨ok.1.1,accepted⟩
    | tail _ h => exact ih ok.2 y h

def Observed (mode : Bool) (p : Program) :=
  approved p = true ∧
  (∀ x ∈ p, available x = true ∧ Permitted mode (LanguageWords.Spelling.asRole ⟨x,false⟩ .binding)) ∧
  (∀ g, Suitable g p → Evaluated p g) ∧
  (∀ assertion, Evaluated p (seed assertion)) ∧
  StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive mode) (.normal none)) =
    .normal (StaticArrow.expected mode)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,ok,?_,fun _ h => effect h,
    fun a => effect (common a p),?_⟩
  · rw [approved,Bool.and_eq_true] at ok
    exact checked ok.2 strict
  · cases strict <;> rfl

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Runtime.Lex.Scanned true true (Negative.bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.WordTable
