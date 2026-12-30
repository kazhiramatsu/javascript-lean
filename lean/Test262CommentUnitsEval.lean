import Test262CommentUnitsTable
import Test262EvalResultTransfer
import Test262LanguageWordsCells

/-!
Both residual comment scans work on UTF-16 code units. Only ASCII neighbours surround the varying unit, so no surrogate pairing can alter recognition. An absent closing delimiter or unsupported remainder is not an empty Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentUnits
open JsProof.Values (Text Number)
open JsProof.Objects
open GeneratorMeta (ascii key num str)
open NumericSpaces (Steps)
open UriCodec (hex hex_iff)
open LiteralSpace (isLine line_iff)
open Objects.Assign (bind_some_iff)

open TopLevel (Env)
open LanguageWords (installed)
open EvalResult (Site Decoded Engine Performs)

/-- The source is a UTF-16 string, not an external byte sequence.
A lone surrogate may be comment data. -/
def line : Text → Text
  | [] => []
  | c::cs => if isLine c then c::cs else line cs

def delimited : Bool → Text → Option Text
  | _,[] => none
  | star,c::cs =>
    if star && c == 47 then some cs
    else delimited (c == 42) cs

def lineSource (u : Nat) := (ascii "//var " ++ [u]) ++ ascii "yy = -1"
def blockSource (u : Nat) := (ascii "/*var " ++ [u]) ++ ascii "xx = 1*/"

def scan : Text → Option Text
  | 47::47::cs => some (line cs)
  | 47::42::cs => delimited false cs
  | _ => none

theorem line_scan (u : Nat) :
    scan (lineSource u) =
      some (if isLine u then u :: ascii "yy = -1" else []) := by
  change some (line (u :: ascii "yy = -1")) = _
  rw [line]
  rfl

/-- The fixed continuation starts with x, so even an injected star
cannot terminate the comment at that boundary. -/
theorem block_scan (u : Nat) : scan (blockSource u) = some [] := by
  change delimited false (u :: ascii "xx = 1*/") = _
  rw [delimited]
  cases eq : u == 42 <;> rfl

def read : Text → Option (Decoded Unit)
  | [] => some .empty
  | c::cs =>
    if isLine c && decide (cs = ascii "yy = -1") then some (.body false ()) else none

def parseText (s : Text) := (scan s).bind read

theorem line_read (u : Nat) :
    parseText (lineSource u) =
      some (if isLine u then .body false () else .empty) := by
  rw [parseText,line_scan]
  cases eq : isLine u with
  | false => rfl
  | true =>
    change read (u :: ascii "yy = -1") = _
    rw [read,eq];rfl

theorem block_read (u : Nat) : parseText (blockSource u) = some .empty := by
  rw [parseText,block_scan];rfl

def zero : Objects.Value := .primitive (.number .posZero)
def minusOne : Objects.Value := .primitive (.number (.ofInt (-1)))

def engine : Engine Unit Env :=
  ⟨parseText,fun direct strict _ s => do
    guard direct
    let t ← s.assign (.script strict) (key "yy") minusOne
    return (.normal minusOne,t)⟩

def Ran (strict : Bool) (text : Text) (slot : Key) (answer cell : Objects.Value) :=
  ∀ old, (installed slot old).assign (.script strict) slot zero = some (installed slot zero) ∧
    Performs engine true ⟨strict,true⟩ (.primitive (.text text)) (installed slot zero)
      (.normal answer) (installed slot cell) ∧
    (installed slot cell).read (.script strict) slot = some cell

theorem skipped (strict : Bool) (slot : Key) (ok : parseText s = some .empty) :
    Ran strict s slot .undef zero :=
  fun _ => ⟨LanguageWords.reassigned ..,.empty (text := s) rfl rfl ok,LanguageWords.read ..⟩

theorem written (strict : Bool) (ok : parseText s = some (.body false ())) :
    Ran strict s (key "yy") minusOne minusOne := by
  intro old
  refine ⟨LanguageWords.reassigned ..,?_,LanguageWords.read ..⟩
  exact Performs.complete (e := engine) (strings := true) (site := ⟨strict,true⟩)
    (arg := .primitive (.text s)) (text := s) (s := installed (key "yy") zero)
    (c := .normal minusOne) (t := installed (key "yy") minusOne) (body := ())
    (directive := false) rfl rfl ok rfl

def answer (cross : Bool) : Objects.Value := if cross then minusOne else .undef
def cell (cross : Bool) : Objects.Value := if cross then minusOne else zero

theorem line_run (strict : Bool) (u : Nat) :
    Ran strict (lineSource u) (key "yy") (answer (isLine u)) (cell (isLine u)) := by
  have h := line_read u
  cases step : isLine u with
  | false => rw [step] at h;exact skipped strict _ h
  | true => rw [step] at h;exact written strict h

theorem block_run (strict : Bool) (u : Nat) :
    Ran strict (blockSource u) (key "xx") .undef zero :=
  skipped strict _ (block_read u)

theorem changed_iff (strict : Bool) (u : Nat) :
    Ran strict (lineSource u) (key "yy") minusOne minusOne ↔
      u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 := by
  rw [← line_iff]
  constructor
  · intro hit
    cases eq : isLine u with
    | true => rfl
    | false =>
      have ok := (line_run strict u .undef).2.1
      rw [eq] at ok
      have same := EvalResult.deterministic (hit .undef).2.1 ok
      cases same.1
  · intro eq
    have hit := line_run strict u
    rw [eq] at hit
    exact hit

end JsProof.Test262.CommentUnits
