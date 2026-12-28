import ObjectRegExpFoldExec
import Test262RegExpModifier

/-! A restricted parser for sequences of atoms and local modifier
groups. Unknown escapes, partial delimiters, invalid flag edits and
non-admitted literal code points all fail closed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.RegExpFold
open Values (Text)
open Objects.RegExpFold (Alphabet Rule Term Allowed)
open RegExpSyntax (Chars Reader)
open RegExpContext.Syntax (edits flags modes)
open Objects.RegExpFault (Input ascii exact_input)

def alphabet (fs : Chars) : Alphabet :=
  if fs.contains 'v' then .sets else if fs.contains 'u' then .unicode else .units

def literal (u : Nat) (ts : Chars) : Option (Term × Chars) :=
  if Allowed u then some (.one (.literal u),ts) else none

def escape (a : Alphabet) : Reader Term
  | 'w' :: ts => some (.one (.wordClass true),ts)
  | 'W' :: ts => some (.one (.wordClass false),ts)
  | 'b' :: ts => some (.wordEdge true,ts)
  | 'B' :: ts => some (.wordEdge false,ts)
  | 'p' :: '{' :: 'L' :: 'u' :: '}' :: ts =>
    if a = .units then none else some (.one (.uppercase true),ts)
  | 'P' :: '{' :: 'L' :: 'u' :: '}' :: ts =>
    if a = .units then none else some (.one (.uppercase false),ts)
  | 'c' :: c :: ts => do
    guard (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))
    literal (c.toNat % 32) ts
  | c :: ts => do
    guard ((bytes "xu0tnvfr^$\\.*+?()[]{}|/").contains c)
    if c = 'u' ∧ ts.head? = some '{' then guard (a ≠ .units)
    let ([u],width) ← Text.chunk '\\' (c :: ts) | none
    literal u ((c :: ts).drop width)
  | [] => none

def atom (a : Alphabet) : Reader Term
  | '.' :: ts => some (.one .dot,ts)
  | '^' :: ts => some (.anchor false,ts)
  | '$' :: ts => some (.anchor true,ts)
  | '\\' :: ts => escape a ts
  | c :: ts => do
    guard (!(bytes "()[]{}|*+?").contains c)
    literal c.toNat ts
  | [] => none

def join (p q : Term) := match p with
  | .empty => q
  | _ => .concat p q

def expression (a : Alphabet) : Nat → Term → Reader Term
  | _,p,[] => some (p,[])
  | _,p,')' :: ts => some (p,')' :: ts)
  | n+1,p,'(' :: '?' :: ts => do
    let (add,remove,ts) ← edits ts
    let (q,')' :: tail) ← expression a n .empty ts | none
    expression a n (join p (.modify add remove q)) tail
  | n+1,p,ts => do
    let (q,tail) ← atom a ts
    expression a n (join p q) tail
  | _,_,_ => none

structure Literal where
  rule : Rule
  flags : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def admits (cs fs : Chars) :=
  flags (bytes "giysumv") fs && !(fs.contains 'u' && fs.contains 'v') &&
    cs.all (fun c => 32 ≤ c.toNat && c.toNat < 127) && cs.length ≤ 128

def compile (x : Input) : Option Literal := do
  let cs ← ascii x.pattern
  let fs ← ascii x.code
  if admits cs fs then
    let (p,[]) ← expression (alphabet fs) cs.length .empty cs | none
    return ⟨⟨p,alphabet fs,modes fs,fs.contains 'g',fs.contains 'y'⟩,x.code⟩
  else none

structure Decoded (x : Input) (p : Literal) : Prop where
  exact : ∃ cs fs, cs.map Char.toNat = x.pattern ∧ fs.map Char.toNat = x.code ∧
    admits cs fs = true ∧ expression (alphabet fs) cs.length .empty cs = some (p.rule.body,[]) ∧
    p.rule.alphabet = alphabet fs ∧ p.rule.mode = modes fs ∧
    p.rule.global = fs.contains 'g' ∧ p.rule.sticky = fs.contains 'y'
  flags : p.flags = x.code

theorem decoded (ok : compile x = some p) : Decoded x p := by
  obtain ⟨cs,body,tail⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨fs,opts,tail⟩ := Objects.Assign.bind_some_iff.mp tail
  split at tail
  next valid =>
    obtain ⟨⟨q,rest⟩,term,done⟩ := Objects.Assign.bind_some_iff.mp tail
    cases rest with
    | cons => cases done
    | nil =>
      cases done
      exact ⟨⟨cs,fs,(exact_input body).1,(exact_input opts).1,valid,term,rfl,rfl,rfl,rfl⟩,rfl⟩
  next => cases tail

theorem braced_ascii (tail : Chars) :
    escape .unicode (['u','{','0','0','6','1','}'] ++ tail) =
      some (.one (.literal 97),tail) ∧
    escape .units (['u','{','0','0','6','1','}'] ++ tail) = none := ⟨rfl,rfl⟩

end JsProof.Test262.RegExpFold
