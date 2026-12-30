import ObjectIntlResolved
import ObjectIntlCanonicalTag
import Test262Reflexivity

/-!
Read the current ECMA-402 option sequence for the three simple
result records. RelativeTimeFormat additionally reads the requested
numbering system. Its absent value comes from locale data, not
a string-valued GetOption fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Snapshot
open Values (Text)
open Options (ascii field names)
open Options.Record (Bag Results string initial read run Reads fetched reads)
open Options.Coercion (reject)

inductive Family where
  | list | relative | segmenter
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.service : Family → Service
  | .list => .list
  | .relative => .relative
  | .segmenter => .segmenter

def Family.fields : Family → List String
  | .list => ["type","style"]
  | .relative => ["style","numeric"]
  | .segmenter => ["granularity"]

def Family.extra : Family → List String
  | .relative => ["numberingSystem"]
  | _ => []

def Family.supplied : Family → List (String × String)
  | .list => [("style","short"),("type","unit")]
  | .relative => [("style","short"),("numeric","auto")]
  | .segmenter => [("lineBreakStyle","loose"),("granularity","word")]

def encoded (s : String) := string (ascii s)
def Family.input (f : Family) (custom : Bool) : Bag :=
  if custom then f.supplied.reverse.map (fun (k,v) => (k,encoded v)) else []

def Family.slots (f : Family) (custom : Bool) : Results :=
  match f with
  | .list => [("type",ascii (if custom then "unit" else "conjunction")),
      ("style",ascii (if custom then "short" else "long"))]
  | .relative => [("style",ascii (if custom then "short" else "long")),
      ("numeric",ascii (if custom then "auto" else "always"))]
  | .segmenter => [("granularity",ascii (if custom then "word" else "grapheme"))]

def Family.output (f : Family) (custom : Bool) (nu : Text) :=
  let extra : Results := match f with | .relative => [("numberingSystem",nu)] | _ => []
  f.slots custom ++ extra

structure Loaded (f : Family) (b : Bag) (out : Results) : Prop where
  schedule : names f.service = "localeMatcher" :: f.extra ++ f.fields
  matcher : Reads f.service b ["localeMatcher"] [("localeMatcher",ascii "best fit")]
  number : ∀ k ∈ f.extra, Get Options.Coercion.reject (initial b) 1 (field k) (.object 1) 2 (.normal .undef,initial b)
  rest : Reads f.service b f.fields out

theorem load (f : Family) (c : Bool) : Loaded f (f.input c) (f.slots c) := by
  refine ⟨by cases f <;> rfl,reads ?_,?_,reads ?_⟩
  · cases f <;> cases c <;> kernel_rfl
  · intro k member
    have absent : read (f.input c) k = .undef := by
      cases f with
      | list | segmenter => cases member
      | relative =>
        cases member with
        | head => cases c <;> rfl
        | tail _ h => cases h
    rw [← absent]
    exact fetched _ _ _
  · cases f <;> cases c <;> kernel_rfl

theorem requested : Canonical.Admitted (ascii "en-us") (ascii "en-US") :=
  Canonical.accepted (by kernel_rfl)

end JsProof.Objects.Intl.Snapshot
