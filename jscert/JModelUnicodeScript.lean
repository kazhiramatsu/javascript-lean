import JModelUnicodeEnv

/-!
The rendered bytes determine which declaration form runs. All environments
meeting the freshness condition are allowed, including ones with unrelated
bindings. Creation leaves each field pending under its constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.UnicodeEnv
open Test262 Unicode Values Objects Objects.TopLevel
open AsyncMachine (Ends)
variable {h : TopLevel.Env} {xs : List Text} {strict privateFields : Bool}
  {ctor : ObjectId} {src : String}

def Returns (strict : Bool) (input : TopLevel.Env) (ctor : ObjectId) (xs : List Text) :
    Bool → Objects.Value → Prop
  | false,v => v = completion strict ∧ ∃ after, Created strict input xs after
  | true,v => v = completion strict ∧ ∃ d, Ends (makeClass strict ctor xs) input d d.env ∧
      d.env.target = input.target ∧ d.env.read (.script strict) classKey = some (.object ctor) ∧
      d.constructorId = ctor ∧ d.pending = fields ctor xs ∧ d.pending.Nodup

theorem completed {v : Objects.Value} :
    Completed strict h ctor xs privateFields v ↔ Returns strict h ctor xs privateFields v := by
  constructor
  · intro run
    cases run with
    | vars ok => exact ⟨rfl,_,variables_iff.mp ok⟩
    | classDecl hit old read id keys fresh =>
      exact ⟨rfl,_,class_iff.mpr hit,old,read,id,keys,fresh⟩
  · cases privateFields with
    | false =>
      rintro ⟨rfl,z,path⟩
      exact .vars (variables_iff.mpr path)
    | true =>
      rintro ⟨rfl,d,path,old,read,id,keys,fresh⟩
      exact .classDecl (class_iff.mp path) old read id keys fresh

theorem owner {key : PrivateName} (hit : key ∈ fields ctor xs) : key.owner = ctor := by
  induction xs with
  | nil => cases hit
  | cons x rest ih =>
    cases hit with
    | head => rfl
    | tail _ more => exact ih more

theorem disjoint_owners {other : ObjectId} {ys : List Text}
    (different : ctor ≠ other) {key : PrivateName} (mem : key ∈ fields ctor xs) :
    key ∉ fields other ys := by
  intro also
  exact different ((owner mem).symm.trans (owner also))

def Script (strict : Bool) (src : String) :=
  ∃ (f : Form) (ns : List Nat) (head : String), headerGrammar head = true ∧
    src = script strict (head ++ render f ns) ∧ ns ≠ [] ∧ Ordered (table f.part) 128 ns ∧
    (names f.part ns).Nodup ∧ (∀ word ∈ names f.part ns, Permitted word) ∧
    ∀ env ctor, Ready f.fields env (names f.part ns) →
      Returns strict env ctor (names f.part ns) f.fields (completion strict)

theorem file : Unicode.Pass strict src ↔ Script strict src := by
  constructor
  · rintro ⟨f,ns,ok⟩
    obtain ⟨head,comment,bound⟩ := ok.source
    exact ⟨f,ns,head,(headerOK_eq head).symm.trans comment,bound,ok.points.1,ok.points.2,
      ok.keys.1,ok.keys.2,fun env c h => completed.mp (ok.normal env c h)⟩
  · rintro ⟨f,ns,head,grammar,bound,nonempty,ordered,unique,allowed,ok⟩
    exact ⟨f,ns,⟨⟨head,(headerOK_eq head).trans grammar,bound⟩,⟨nonempty,ordered⟩,
      ⟨unique,allowed⟩,fun env c h => completed.mpr (ok env c h)⟩⟩

end JsProof.JSCert.Registered.UnicodeEnv
