import ObjectIntlLanguageEntry
import ObjectIntlCanonicalResult
import ObjectIntlOptions

/-!
ECMA-402 (2026) §§15.1, 15.3. Plain tags of the immutable
alias-free fragment with no keyword overrides, options, subclassing or
side effects during initialization. The region is not maximized when
looking up time zones.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Info
open Values (Text)
open Options (ascii)

inductive Tag where
  | ar | de | en | ja | ko | sv | tr | zh | us
  deriving DecidableEq, Repr, Lean.ToExpr

def Tag.raw : Tag → Text
  | .ar => ascii "ar"
  | .de => ascii "de"
  | .en => ascii "en"
  | .ja => ascii "ja"
  | .ko => ascii "ko"
  | .sv => ascii "sv"
  | .tr => ascii "tr"
  | .zh => ascii "zh"
  | .us => ascii "en-US"

def Tag.region : Tag → Option Text
  | .us => some (ascii "US")
  | _ => none

variable {S : Type}

/-- Proper two-letter languages with no deprecated spellings in these tags. -/
theorem plain (tag : Tag) :
    Language.language (Language.parts tag.raw).1 = true ∧
    Language.rejected tag.raw = false ∧ Strings.allowed tag.raw = true := by
  cases tag <;> exact ⟨rfl,rfl,rfl⟩

def allocated (proto : ObjectId) (h : Heap S) := h.allocate {prototype:=some proto}

structure Constructed (tag : Tag) (proto : ObjectId) (h : Heap S) : Prop where
  fresh : h.node h.nodes.length = none
  prototype : (allocated proto h).2.node h.nodes.length = some {prototype:=some proto}
  enter : ∀ ops codec abrupt resume,
    LocaleEntry.run ops codec (.tag (Locales.text tag.raw)) (allocated proto h).2 abrupt resume =
      resume tag.raw (allocated proto h).2.nodes.length
        ((allocated proto h).2.allocate {}).2
  branded : ∀ old,
    initialized (register old h.nodes.length .locale) Service.locale.name (.object h.nodes.length) = true

theorem constructed (tag : Tag) (proto : ObjectId) (h : Heap S) : Constructed tag proto h := by
  refine ⟨Heap.allocate_fresh h {prototype:=some proto},Heap.node_allocate h _,?_,fun old => initialized_here old _ _⟩
  intro ops codec abrupt resume
  have text : codec.asText (Locales.text tag.raw) = some (.normal tag.raw) := by
    change (if Strings.allowed tag.raw then some (Completion.normal tag.raw) else none) = _
    rw [(plain tag).2.2]; rfl
  rw [LocaleEntry.run]
  dsimp only [LocaleEntry.Request.subject, LocaleEntry.Request.args,List.headD]
  rw [text]
  dsimp only [Bind.bind, Option.bind, LocaleEntry.Request.options,LocaleEntry.prepare,Outcome.bind]
  rw [(plain tag).2.1]
  rfl

end JsProof.Objects.Intl.Info
