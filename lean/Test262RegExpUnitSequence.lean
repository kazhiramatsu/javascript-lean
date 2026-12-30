import ObjectRegExpUnitParts
import Test262RegExpParse

/-! Decode one Unicode code unit before attaching a quantifier.
Braced Unicode escapes are outside this legacy fragment. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnitParts
open Values (Text)
open RegExpCore (Class Member Pattern)

def atom (s : Text) : Option (Class × Text) := match s with
  | 91::xs => do
    let (ms,t) ← parts s.length xs
    return (⟨ms,false⟩,t)
  | _ => do
    let (u,t) ← read s
    return (⟨[.atom (.literal u)],false⟩,t)

inductive Atom : Text → Class → Text → Prop where
  | set : Parts xs ms t → Atom (91::xs) ⟨ms,false⟩ t
  | unit : Read s u t → Atom s ⟨[.atom (.literal u)],false⟩ t

theorem atom_read (ok : atom s = some (q,t)) : Atom s q t := by
  unfold atom at ok
  split at ok
  next =>
    obtain ⟨⟨ms,v⟩,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    exact .set (parsed a)
  next =>
    obtain ⟨⟨u,v⟩,a,b⟩ := Assign.bind_some_iff.mp ok
    cases b
    exact .unit (read_one a)

def quantify (q : Class) : Text → Pattern × Text
  | 42::xs => (.times 0 none true (.one q),xs)
  | 43::xs => (.times 1 none true (.one q),xs)
  | 63::xs => (.times 0 (some 1) true (.one q),xs)
  | xs => (.one q,xs)

def expression (p : Pattern) : Nat → Text → Option Pattern
  | 0,_ => none
  | n+1,s => match s with
    | [] => some p
    | _ => do
      let (q,t) ← atom s
      let (a,v) := quantify q t
      expression (Test262.RegExpSyntax.join p a) n v

inductive Terms : Text → Pattern → Pattern → Prop where
  | stop : Terms [] p p
  | next : Atom s q t → quantify q t = (a,v) →
      Terms v (Test262.RegExpSyntax.join p a) r → Terms s p r

theorem terms (ok : expression p n s = some q) : Terms s p q := by
  induction n generalizing p s with
  | zero => cases ok
  | succ n ih =>
    unfold expression at ok
    split at ok
    next => cases ok;exact .stop
    next =>
      obtain ⟨⟨a,t⟩,hit,b⟩ := Assign.bind_some_iff.mp ok
      cases pair : quantify a t with
      | mk x v =>
        dsimp only at b
        rw [pair] at b
        exact .next (atom_read hit) pair (ih b)

end JsProof.Objects.RegExpUnitParts
