import Test262EvalSpacingText
import Test262ClassicForEmptyScope
import Test262AccessorCatalogueAccess

/-!
The direct eval engine is parameterized by caller strictness. Project the global and local variable environments to x, using the common var-binding transition. All property reads use the same unmodified Number constructor. No eval body can add or mutate other properties in this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSpacing
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open BranchSyntaxEval (space skip skip_gap)
open AnnexProperty (allowed permit)

open ClassicForDeep (Cell)
open ClassicForEmpty (evalVar)
open AccessorCatalogue (Family realm callable numeric resolve Resolved)
open IntrinsicType (typeOf)
open ForOf (Scalar)

def infinity := numeric .posInfinity
def property := IntrinsicType.Path.field "Number" "POSITIVE_INFINITY"
def getInfinity := resolve realm 0 property

theorem number_slot : getInfinity = some infinity := rfl

theorem descriptor :
    (AccessorCatalogue.constructor .number).own (key "POSITIVE_INFINITY") =
      some (.data infinity false false false) := rfl

theorem field_reads (callbacks : Objects.Calls Unit) :
    Objects.Get callbacks realm 0 (key "Number") (.object 0) 4
      (.normal (.object Family.number.global),realm) ∧
    Objects.Get callbacks realm Family.number.global (key "POSITIVE_INFINITY")
      (.object Family.number.global) 4 (.normal infinity,realm) := by
  have first : AccessorCatalogue.Reads realm 0 (key "Number") (.object Family.number.global) :=
    AccessorCatalogue.data_iff.mp rfl
  have second : AccessorCatalogue.Reads realm Family.number.global
      (key "POSITIVE_INFINITY") infinity :=
    AccessorCatalogue.data_iff.mp rfl
  exact ⟨first.unchanged _ _,second.unchanged _ _⟩

/-- A loose eval that reuses a global var binding preserves its previous
value until the initializer executes. A strict eval always shadows it. -/
def previous : Bool → Cell → Scalar
  | false,.own _ v => v
  | _,_ => .undef

def assigned (strict : Bool) (h : Cell) :=
  ((evalVar strict h).holding (previous strict h)).put strict (.num 0)

theorem lookup (strict : Bool) (h : Cell) :
    assigned strict h = some ((evalVar strict h).holding (.num 0)) ∧
    ((evalVar strict h).holding (.num 0)).read = some (.num 0) :=
  ⟨(ClassicForEmpty.resolve _ _ _ _).2,
    (ClassicForEmpty.resolve _ strict _ .undef).1⟩

def written (strict : Bool) (h : Cell) :=
  ((evalVar strict h).holding (.num 0)).global

theorem fresh : written false .missing = .own true (.num 0) := rfl

theorem private_scope (h : Cell) : written true h = h := rfl

theorem reuse (flag : Bool) (old : Scalar) :
    written false (.own flag old) = .own flag (.num 0) := rfl

theorem idempotent (strict : Bool) (h : Cell) :
    written strict (written strict h) = written strict h := by
  cases strict <;> cases h <;> rfl

def parseText (text : Text) : Option (EvalResult.Decoded Term) :=
  (decode text).map (.body false ·)

def interpret (direct strict : Bool) (expr : Term) (h : Cell) :
    Option (EvalResult.Completion × Cell) := do
  guard direct
  match expr with
  | .infinity => pure (.normal (← getInfinity),h)
  | .group => pure (.normal (typeOf callable (num 0)),h)
  | .bound =>
    let t ← assigned strict h
    let .num n ← t.read | none
    pure (.normal (typeOf callable (num n)),t.global)

def engine : EvalResult.Engine Term Cell := ⟨parseText,interpret⟩

def Term.value : Term → V
  | .infinity => EvalSpacing.infinity
  | .bound | .group => str "number"

def Term.after (e : Term) (strict : Bool) (h : Cell) :=
  match e with
  | .bound => written strict h
  | _ => h

theorem interpreted (strict : Bool) (e : Term) (h : Cell) :
    interpret true strict e h = some (.normal e.value,e.after strict h) := by
  cases e with
  | infinity | group => rfl
  | bound =>
    unfold interpret
    exact repack (permit rfl) (repack (lookup strict h).1 (repack (lookup strict h).2 rfl))

def invoke (strict : Bool) (h : Cell) (s : Text) :=
  EvalResult.perform engine true ⟨strict,true⟩ (.primitive (.text s)) h

theorem blocked (strict : Bool) (h : Cell) (s : Text) :
    EvalResult.perform engine false ⟨strict,true⟩ (.primitive (.text s)) h = none := rfl

theorem direct {s e} (seen : Spelling s e) (strict : Bool) (h : Cell) :
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s)) h
      (.normal e.value) (e.after strict h) := by
  have parsed : engine.parse s = some (.body false e) := by
    change parseText s = _
    rw [parseText,decode_iff.mpr seen]
    rfl
  have out : interpret true ((EvalResult.Site.mk strict true).strict false) e h =
      some (.normal e.value,e.after strict h) := by
    cases strict <;> exact interpreted _ _ _
  exact EvalResult.Performs.complete (site := ⟨strict,true⟩)
    (arg := .primitive (.text s)) (s := h) (c := .normal e.value) rfl rfl parsed out

theorem invoke_iff {strict h s c t} :
    invoke strict h s = some (c,t) ↔
    ∃ e, Spelling s e ∧ c = .normal e.value ∧ t = e.after strict h := by
  constructor
  · intro ok
    cases seen : decode s with
    | none =>
      have no : engine.parse s = none := by
        change parseText s = _
        rw [parseText,seen]; rfl
      obtain ⟨_,_,r⟩ := unpack ok
      obtain ⟨_,someBody,_⟩ := unpack r
      rw [no] at someBody; cases someBody
    | some e =>
      have body := decode_iff.mp seen
      have eq := Option.some.inj (ok.symm.trans (EvalResult.perform_iff.mpr (direct body strict h)))
      exact ⟨e,body,Prod.mk.inj eq⟩
  · rintro ⟨e,seen,rfl,rfl⟩
    exact EvalResult.perform_iff.mpr (direct seen strict h)

theorem property_gaps {a b : Text} (left : a.all space = true)
    (right : b.all space = true) (strict : Bool) (h : Cell) :
    invoke strict h (bracket a b) = some (.normal infinity,h) :=
  invoke_iff.mpr ⟨_,.bracket a b left right,rfl,rfl⟩

theorem type_gap {a : Text} (gap : a.all space = true) (nonempty : a ≠ [])
    (strict : Bool) (h : Cell) :
    invoke strict h (binding a) = some (.normal (str "number"),written strict h) :=
  invoke_iff.mpr ⟨_,.binding a gap nonempty,rfl,rfl⟩

end JsProof.Test262.EvalSpacing
