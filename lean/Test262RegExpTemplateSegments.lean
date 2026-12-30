import Test262RegExpTemplateScan
import Test262RegExpNameMatchSource

/-! A line boundary may separate complete statements or trivia.
Every segment uses the existing scanner at the cumulative byte
offset. Store kinds as hints only, leaving full tokens existential. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
namespace JsProof.Test262.RegExpTemplateSegments
open RegExpTemplateScan (initial continuation)
open RegExpArrowScan (permitted)
open RegExpNameParts (join Spells)
open Objects.Assign (bind_some_iff)

abbrev Words := List Lex.Kind

structure Segment where
  src : String
  pos : Nat
  width : Nat
  words : Words
  deriving Lean.ToExpr

def okWord : Lex.Kind → Bool
  | .word "return" => false
  | _ => true

def terminal (ts : Lex.Tokens) := match ts.reverse with
  | [] => true
  | t::_ => match t.kind with
    | .semi => true
    | _ => false

def scan (first : Bool) (pos width : Nat) (s : String) : Option Lex.Tokens := do
  let ts ← if first then initial width s else continuation pos width s
  guard (terminal ts)
  return ts

def read : Bool → Nat → List String → Option Lex.Tokens
  | _,_,[] => some []
  | first,n,s::ss => do
    let x ← scan first n s.utf8ByteSize s
    return x ++ (← read false (n+s.utf8ByteSize) ss)

def projected (first : Bool) (n w : Nat) (s : String) : Option Words := do
  let ts ← scan first n w s
  guard (ts.all (fun t => okWord t.kind) && permitted ts)
  return ts.map Lex.Token.kind

theorem append_permitted {xs ys : Lex.Tokens} (roles : xs.all (fun t => okWord t.kind) = true)
    (a : permitted xs = true) (b : permitted ys = true) : permitted (xs ++ ys) = true := by
  induction xs with
  | nil => exact b
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp roles
    change okWord t.kind = true at head
    rw [permitted] at a
    rw [List.cons_append,permitted]
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp a
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih tail rest⟩
    cases eq : t.kind <;> rw [eq] at first <;> try exact first
    rename_i name
    rw [eq] at head
    by_cases same : name = "return"
    · subst name;cases head
    · by_cases arrow : name = "=>"
      · subst name;exact first
      · unfold RegExpArrowScan.permitted.match_1
        dsimp only
        rw [dite_eq_right same,dite_eq_right arrow]

theorem append_kinds (xs ys : Lex.Tokens) :
    (xs ++ ys).map Lex.Token.kind = xs.map Lex.Token.kind ++ ys.map Lex.Token.kind := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x.kind :: ·) ih

end JsProof.Test262.RegExpTemplateSegments
