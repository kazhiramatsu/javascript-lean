import TestNegativeTargetsLex

/-!
An assignment or update can only write a reference. This uses the projection
of ECMA-262 (2025) §8.6.4 needed by §§13.4 and 13.15.1. Left-hand sides
that may be destructuring assignment patterns are outside the fragment.
Legacy engine acceptance of ordinary writes to calls is kept out of scope.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Targets

inductive Use where
  | assign (op : Assign)
  | prefixUpdate | postfixUpdate
  deriving Repr

inductive Computation where
  | unary | binary | update | construct | optional
  | assignment | comma | conditional | arrow | object | function | classValue
  deriving Repr

inductive Target where
  | atom (a : Atom)
  | property | call
  | computed (kind : Computation)
  | grouped (inner : Target)
  deriving Repr

def Use.allowsLegacy : Use → Bool
  | .assign .logical => false
  | _ => true

/-- These are necessary conditions for the statement forms below. For
    non-logical operations the call rule deliberately over-approximates
    the standard, leaving legacy engine discrepancies unclassified. -/
inductive Permitted (strict : Bool) (use : Use) : Target → Prop where
  | identifier : Permitted strict use (.atom .name)
  | restricted : strict = false → Permitted strict use (.atom .restricted)
  | property : Permitted strict use .property
  | legacy : use.allowsLegacy = true → Permitted strict use .call
  | grouped : Permitted strict use inner → Permitted strict use (.grouped inner)

def invalid (strict : Bool) (use : Use) : Target → Bool
  | .atom .name | .property => false
  | .atom .restricted => strict
  | .call => !use.allowsLegacy
  | .grouped t => invalid strict use t
  | .atom .thisValue | .atom .literal | .computed _ => true

theorem Permitted.valid {strict use target} (ok : Permitted strict use target) :
    invalid strict use target = false := by
  induction ok with
  | identifier | property => rfl
  | restricted h => exact h
  | legacy h => rw [invalid, h]; rfl
  | grouped _ ih => exact ih

theorem invalid_sound {strict use target} (h : invalid strict use target = true) :
    ¬ Permitted strict use target := by
  intro ok
  rw [ok.valid] at h
  cases h

theorem invalid_complete {strict use target} (h : invalid strict use target = false) :
    Permitted strict use target := by
  induction target with
  | atom a =>
    cases a with
    | name => exact .identifier
    | restricted => exact .restricted h
    | literal | thisValue => cases h
  | property => exact .property
  | call =>
    cases e : use.allowsLegacy with
    | false => rw [invalid, e] at h; cases h
    | true => exact .legacy e
  | computed => cases h
  | grouped _ ih => exact .grouped (ih h)

/-- These expressions only stand for a complete assignment target when
    enclosed in parentheses. In particular, x => y = 1, x ? y : z = 1,
    x = y = 1 and x, y = 1 are all intentionally excluded here. -/
inductive Enclosed : List T → Computation → Prop where
  | assignment : Enclosed [.atom .name, .assign op, .atom a] .assignment
  | comma : Enclosed [.atom a, .comma, .atom .name, .assign op, .atom b] .comma
  | conditional : Enclosed [.atom a, .question, .atom b, .colon, .atom c] .conditional
  | arrowSingle : Enclosed [.atom .name, .arrow, .atom a] .arrow
  | arrowOne : Enclosed [.lp, .atom .name, .rp, .arrow, .atom a] .arrow
  | arrowNone : Enclosed [.lp, .rp, .arrow, .atom a] .arrow
  | arrowBlock : Enclosed [.lp, .rp, .arrow, .lc, .rc] .arrow
  | arrowObject : Enclosed [.lp, .rp, .arrow, .lp, .lc, .rc, .rp] .arrow
  | asyncArrow : Enclosed ts .arrow → Enclosed (.asyncKw :: ts) .arrow
  | object : Enclosed [.lc, .rc] .object
  | fn : Enclosed [.fn, .lp, .rp, .lc, .rc] .function
  | generator : Enclosed [.fn, .star, .lp, .rp, .lc, .rc] .function
  | asyncFn : Enclosed [.asyncKw, .fn, .lp, .rp, .lc, .rc] .function
  | asyncGen : Enclosed [.asyncKw, .fn, .star, .lp, .rp, .lc, .rc] .function
  | classValue : Enclosed [.classKw, .lc, .rc] .classValue

/-- No unparenthesized conditional, arrow, comma or assignment term. -/
inductive Spelling : List T → Target → Prop where
  | atom : Spelling [.atom a] (.atom a)
  | property : Spelling [.atom .name, .dot, .atom .name] .property
  | optional : Spelling [.atom .name, .optional, .atom .name] (.computed .optional)
  | call : Spelling [.atom .name, .lp, .rp] .call
  | unary : Spelling [.unary, .atom a] (.computed .unary)
  | sign : Spelling [.sign, .atom a] (.computed .unary)
  | unaryMember : Spelling [.unary, .atom .name, .dot, .atom .name] (.computed .unary)
  | post : Spelling [.atom .name, .update] (.computed .update)
  | pre : Spelling [.update, .atom .name] (.computed .update)
  | add : Spelling [.atom a, .sign, .atom b] (.computed .binary)
  | multiply : Spelling [.atom a, .star, .atom b] (.computed .binary)
  | binary : Spelling [.atom a, .binary, .atom b] (.computed .binary)
  | construct : Spelling [.construct, .atom .name] (.computed .construct)
  | constructCall : Spelling [.construct, .atom .name, .lp, .rp] (.computed .construct)
  | grouped : rest = inner ++ [.rp] → Spelling inner t → Spelling (.lp :: rest) (.grouped t)
  | enclosed : rest = inner ++ [.rp] → Enclosed inner k →
      Spelling (.lp :: rest) (.grouped (.computed k))

end JsProof.Test262.Negative.Targets
