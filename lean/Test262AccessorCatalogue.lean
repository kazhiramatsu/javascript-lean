import Test262AccessorCataloguePartition

/-!
The directive value is observable only if no statement replaces it. Each certificate includes at least one successful typeof condition. A false if without an else yields undefined in both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)


variable {S : Type} {h : Heap S} {gl : ObjectId} {calls : Callability} {p : Program}

/-- StatementList evaluation threads the previous completion value.
An if without an else, with a false condition, overwrites it with
undefined. Unrecognized accesses and failing tests cannot pass. -/
def execute (h : Heap S) (gl : ObjectId) (calls : Callability) :
    Program → V → Option (Objects.Outcome S V)
  | [],prior => some (.normal prior,h)
  | q :: qs,_ =>
    if one h gl calls q then execute h gl calls qs .undef else none

def last (p : Program) (prior : V) := if p.isEmpty then prior else Objects.Value.undef

theorem execution (prior : V) (out : Objects.Outcome S V) :
    execute h gl calls p prior = some out ↔
      Passed h gl calls p ∧ out = (.normal (last p prior),h) := by
  induction p generalizing prior with
  | nil =>
    constructor
    · intro ok; cases ok; exact ⟨.nil,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | cons q p ih =>
    have empty : last p .undef = last (q::p) prior := by cases p <;> rfl
    rw [execute]
    constructor
    · intro ok
      cases b : one h gl calls q with
      | false => rw [b] at ok; cases ok
      | true =>
        rw [b,ite_eq_left rfl] at ok
        obtain ⟨steps,final⟩ := (ih .undef).mp ok
        rw [empty] at final
        exact ⟨.step (one_iff.mp b) steps,final⟩
    · rintro ⟨steps,final⟩
      cases steps with
      | step read rest =>
        rw [one_iff.mpr read,ite_eq_left rfl]
        rw [← empty] at final
        exact (ih .undef).mpr ⟨rest,final⟩

def prior (strict : Bool) := if strict then str "use strict" else Objects.Value.undef

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    p.isEmpty = false ∧ Passed realm 0 callable p

theorem pass_both {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (cert : Verified false body ts p)
    (count : (decide (p.length ≤ 96) && !p.isEmpty) = true)
    (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨fits,someTest⟩ := (Bool.and_eq_true _ _).mp count
  obtain ⟨chars,read,passed⟩ := whole cert (of_decide_eq_true fits)
  exact ⟨ts,p,lexedWith lex bind comment chars strict,read,(Bool.not_eq_true' _).mp someTest,passed⟩

theorem Pass.normal {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      execute realm 0 callable p (prior strict) = some (.normal .undef,realm) ∧
      ∀ q ∈ p, Satisfied realm 0 callable q := by
  obtain ⟨ts,p,chars,read,nonempty,proof⟩ := ok
  refine ⟨ts,p,chars,read,(execution ..).mpr ⟨proof,?_⟩,fun _ mem => proof.atSite mem⟩
  rw [last,nonempty]
  rfl

theorem replay {strict src} :
    Pass strict src ↔ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨ts,p,chars,read,nonempty,proof⟩
    exact ⟨ts,p,chars,read,(Bool.and_eq_true _ _).mpr ⟨(Bool.not_eq_true' _).mpr nonempty,valid_iff.mpr proof⟩⟩
  · rintro ⟨ts,p,chars,read,ok⟩
    obtain ⟨nonempty,checked⟩ := (Bool.and_eq_true _ _).mp ok
    exact ⟨ts,p,chars,read,(Bool.not_eq_true' _).mp nonempty,valid_iff.mp checked⟩

end JsProof.Test262.AccessorCatalogue
