import Test262Source
import Test262UnicodeSpelling
import Test262UnicodeDeclarations

/-!
A successful proof fixes the exact source, the lexical witnesses, the
decoded keys and the observable effect of declaration instantiation.
The strict directive is the only value-producing statement. Each
uninitialized var, the class declaration and a trailing empty statement
have empty completion values.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode
open Values Objects Objects.TopLevel

def directive : Objects.Value := .primitive (.text [117,115,101,32,115,116,114,105,99,116])

def completion (strict : Bool) : Objects.Value := if strict then directive else .undef

def Ready (fields : Bool) (env : Env) (xs : List Text) : Prop :=
  if fields then fresh env [95]
  else env.target.extensible = true ∧ ∀ n ∈ xs, fresh env n

/-- Freshness is satisfiable for every certificate, independent of size. -/
theorem empty_ready (fields : Bool) (xs : List Text) : Ready fields ⟨{},[]⟩ xs := by
  cases fields with
  | false => exact ⟨rfl, fun _ _ => ⟨rfl,rfl⟩⟩
  | true => exact ⟨rfl,rfl⟩

inductive Completed (strict : Bool) (input : Env) (ctor : ObjectId) (xs : List Text) :
    Bool → Objects.Value → Prop where
  | vars {after : Env} : Installed strict input xs after →
      Completed strict input ctor xs false (completion strict)
  | classDecl {d : Definition} : defineClass strict ctor input xs = some d →
      d.env.target = input.target → d.env.read (.script strict) classKey = some (.object ctor) →
      d.constructorId = ctor → d.pending = fields ctor xs → d.pending.Nodup →
      Completed strict input ctor xs true (completion strict)

structure Executes (strict : Bool) (effective : String) (f : Form) (ns : List Nat) : Prop where
  source : ∃ header, headerOK header = true ∧ effective = script strict (header ++ render f ns)
  points : ns ≠ [] ∧ Ordered (table f.part) 128 ns
  keys : (names f.part ns).Nodup ∧ ∀ word ∈ names f.part ns, Permitted word
  normal : ∀ env ctor, Ready f.fields env (names f.part ns) →
    Completed strict env ctor (names f.part ns) f.fields (completion strict)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ f ns, Executes strict effective f ns

private theorem populated {p : Proposal} (ok : p.ok = true) : expand p.runs ≠ [] := by
  have full := (Bool.and_eq_true_iff.mp ok).1
  cases h : p.runs with
  | nil => rw [h] at full; cases full
  | cons pair tail =>
    obtain ⟨a,d⟩ := pair
    exact List.cons_ne_nil _ _

theorem certifies {raw header body : String} {p : Proposal}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (text : body = p.text) (verified : p.ok = true) (strict : Bool) :
    Executes strict (script strict raw) p.form (expand p.runs) := by
  have ordered := checkRuns_sound (Bool.and_eq_true_iff.mp verified).2
  have decoded := ordered.names p.form.part
  refine ⟨⟨header,comment,?_⟩,⟨populated verified,ordered⟩,decoded,?_⟩
  · rw [bind,text]
    rfl
  · intro env ctor ready
    cases h : p.form.fields <;> rw [h] at ready
    · obtain ⟨_,run⟩ := install strict ready.1 decoded.1 ready.2
      exact .vars run
    · obtain ⟨_,built,target,binding,identity,pending,distinct⟩ :=
        define strict ctor ready decoded.1
      exact .classDecl built target binding identity pending distinct

theorem pass {raw header body : String} {p : Proposal}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (text : body = p.text) (verified : p.ok = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨_,_,certifies bind comment text verified strict⟩

end JsProof.Test262.Unicode
