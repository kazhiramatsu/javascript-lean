import ObjectRegExpMeasuredAtoms

/-! Extend the existing exact repeat, capture clearing and disjunction
rules with anchors, numbered references and width-aware input atoms.
Erasing these nonbinding nodes gives the source-order name layout used
by the independent conflict and forward-reference checker. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

namespace JsProof.Objects.RegExpMeasured
open Values (Text)
open RegExpIndices (Span)
open RegExpNames (Names)
open RegExpTracks (State Matcher Continuation Reply Forward Hit portion)

open RegExpTracks (choose repeatExactly retry loop_forward)

inductive Term where
  | empty
  | atom (c : RegExpUnit.Atom)
  | mark (last : Bool)
  | named (key : Text)
  | number (i : Nat)
  | capture (name : Option Text) (p : Term)
  | seq (p q : Term)
  | alt (p q : Term)
  | times (n : Nat) (p : Term)
  deriving Lean.ToExpr, Repr

def Term.skeleton : Term → RegExpTracks.Term
  | .empty | .atom _ | .mark _ | .number _ => .empty
  | .named key => .back key
  | .capture name p => .capture name p.skeleton
  | .seq p q => .seq p.skeleton q.skeleton
  | .alt p q => .alt p.skeleton q.skeleton
  | .times n p => .times n p.skeleton

def Term.names (t : Term) := t.skeleton.names

def Term.numbered (count : Nat) : Term → Bool
  | .number i => decide (0 < i ∧ i ≤ count)
  | .capture _ p | .times _ p => p.numbered count
  | .seq p q | .alt p q => p.numbered count && q.numbered count
  | _ => true

def Term.checked (p : Term) :=
  p.skeleton.checked p.names && p.numbered p.names.length

theorem legal (ok : Term.checked p = true) :
    p.skeleton.Legal p.names ∧ p.numbered p.names.length = true := by
  obtain ⟨yes,count⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(RegExpTracks.separated _).mp yes,count⟩

def compile (s : Text) (u : Bool) (ns : Names) : Nat → Term → Matcher
  | _,.empty => fun x k => k x
  | _,.atom c => advance s u c
  | _,.mark last => mark s last
  | _,.number j => complete s u (number s j)
  | _,.named key => complete s u (RegExpTracks.reference s ns key)
  | i,.capture _ p => fun x k => compile s u ns (i+1) p x fun y => k (x.store i y)
  | i,.seq p q => fun x k => compile s u ns i p x fun y =>
      compile s u ns (i+p.names.length) q y k
  | i,.alt p q => choose (compile s u ns i p) (compile s u ns (i+p.names.length) q)
  | i,.times n p => repeatExactly i p.names.length (compile s u ns i p) n

theorem compile_forward (p : Term) (i : Nat) : Forward s (compile s unicode ns i p) := by
  induction p generalizing i with
  | empty => exact fun x ok k z yes => ⟨_,ok,Nat.le_refl _,yes⟩
  | atom => exact advance_forward _ _ _
  | mark => exact mark_forward _ _
  | number => exact complete_forward (number_forward _ _)
  | named => exact complete_forward RegExpTracks.reference_forward
  | times n p ih => exact loop_forward (ih _)
  | capture key p ih =>
    intro x ok k z yes
    rw [compile] at yes
    obtain ⟨y,valid,le,rest⟩ := ih (i+1) x ok _ _ yes
    exact ⟨_,valid.store le i,le,rest⟩
  | seq p q hp hq =>
    intro x ok k z yes
    rw [compile] at yes
    obtain ⟨y,valid,le,rest⟩ := hp i x ok _ _ yes
    obtain ⟨w,h,l,done⟩ := hq _ y valid _ _ rest
    exact ⟨w,h,Nat.le_trans le l,done⟩
  | alt p q hp hq =>
    intro x ok k z yes
    rw [compile] at yes
    cases eq : compile s unicode ns i p x k with
    | none =>
      rw [choose,eq] at yes
      cases yes
    | some a =>
      cases a with
      | none => rw [retry eq] at yes;exact hq _ _ ok _ _ yes
      | some y => rw [choose,eq] at yes;cases yes;exact hp i x ok k _ eq

end JsProof.Objects.RegExpMeasured
