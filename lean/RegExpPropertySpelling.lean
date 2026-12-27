import RegExpPropertyBlocks
import RegExpPropertyIndex

/-!
A generative grammar for an anchored nonempty repetition in Unicode
mode. The harness call, regexp literal and diagnostic string all use
the same property spelling. There is no free parser for the rest of
a Script. Every space, delimiter and line break is part of the grammar.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Property.Spelling

def hex (v : Nat) : Char :=
  let n := v % 16
  Char.ofNat (if n < 10 then 48+n else 55+n)

def point (n : Nat) : List Char :=
  ['0','x',hex (n/1048576), hex (n/65536),hex (n/4096),hex (n/256),hex (n/16),hex n]

def interval (p : Nat × Nat) : List Char :=
  '[' :: (point p.1 ++ [',',' '] ++ point p.2 ++ [']'])

def line (first : Bool) : List Char :=
  if first then ['\n',' ',' ',' ',' '] else [',','\n',' ',' ',' ',' ']

def lines (entry : α → List Char) : Bool → List α → List Char
  | _, [] => []
  | first, x :: xs => (line first ++ entry x) ++ lines entry false xs

def part (entry : α → List Char) (first : Bool) (xs : List α) :=
  String.ofList (lines entry first xs)

theorem lines_append (entry : α → List Char) (first : Bool) (xs ys : List α)
    (start : xs ≠ []) :
    lines entry first (xs ++ ys) = lines entry first xs ++ lines entry false ys := by
  induction xs generalizing first with
  | nil => exact False.elim (start rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, lines, List.append_nil]
    | cons y ys =>
      have tail := ih false (List.cons_ne_nil _ _)
      rw [List.cons_append, lines, tail]
      exact (List.append_assoc _ _ _).symm

/-- A split before an entry cannot consume the separating comma. -/
theorem join {entry : α → List Char} {first : Bool} {xs ys : List α} {left right : String}
    (a : left = part entry first xs) (b : right = part entry false ys)
    (started : xs.isEmpty = false) :
    left ++ right = part entry first (xs ++ ys) := by
  have positive : xs ≠ [] := by intro h; rw [h] at started; contradiction
  rw [a,b]
  unfold part
  rw [lines_append entry first xs ys positive, String.ofList_append]

def name (negative : Bool) := if negative then "nonMatchSymbols" else "matchSymbols"

def introText (negative : Bool) :=
  (if negative then "\n" else "\n\n") ++ "const " ++ name negative ++
    " = buildString({\n  loneCodePoints: ["

def close (empty : Bool) := if empty then "]" else "\n  ]"

def between (empty : Bool) := close empty ++ ",\n  ranges: ["

def call (negative : Bool) (alias : String) :=
  let symbol := (if negative then "P{" else "p{") ++ alias ++ "}"
  "testPropertyEscapes(\n  /^\\" ++ symbol ++ "+$/u,\n  " ++ name negative ++
    ",\n  \"\\\\" ++ symbol ++ "\"\n);\n"

def calls (negative : Bool) : List String → String
  | [] => ""
  | alias :: rest => call negative alias ++ calls negative rest

def finish (negative : Bool) (names : List String) (empty : Bool) :=
  close empty ++ "\n});\n" ++ calls negative names

def assemble (head singles gap ranges tail : String) :=
  head ++ (singles ++ (gap ++ (ranges ++ tail)))

def build (negative : Bool) (names : List String) (block : Block) :=
  assemble (introText negative) (part point true block.single)
    (between block.single.isEmpty) (part interval true block.ranges)
    (finish negative names block.ranges.isEmpty)

theorem built {n : Bool} {names : List String} {xs : List Nat} {ys : Intervals}
    {head singles gap ranges tail : String}
    (a : head = introText n) (b : singles = part point true xs)
    (c : gap = between xs.isEmpty) (d : ranges = part interval true ys)
    (e : tail = finish n names ys.isEmpty) :
    assemble head singles gap ranges tail = build n names ⟨xs,ys⟩ := by
  rw [a,b,c,d,e]
  rfl

def emptyTest := "\nassert(\n  !/\\P{Any}/u.test(\"\"),\n  \"`\\\\P{Any}` should match nothing (not even the empty string)\"\n);\n"

def endText (aliases : List String) : Option Block → String
  | some block => build true aliases block
  | none => emptyTest

end JsProof.RegExp.Property.Spelling
